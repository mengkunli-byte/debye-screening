import DBBondPath

/-!
# Stopping and projecting an FK path from a mesh box

R is the number of mesh sites per coarse edge. The coarse interior is a
box of index coordinates 0,…,n translated from a lower corner o of the
ambient lattice. The comparison event need be checked only in a 7R square.
No boundary test on the physical boundary of the box is made.
-/
noncomputable section
open Finset
namespace Debye.Cross
open RealBox

def axis (o R x : ℕ) := (x-o)/R
def cellAt (o : Cell) (R : ℕ) (x : Cell) := (axis o.1 R x.1,axis o.2 R x.2)

def interior (o : Cell) (R n : ℕ) (x : Cell) :=
  o.1 ≤ x.1 ∧ o.2 ≤ x.2 ∧ InBox n (cellAt o R x)

/-- Exactly seven coarse intervals in each direction, clipped to the lattice. -/
def collar (o : Cell) (R : ℕ) (u y : Cell) :=
  o.1+u.1*R ≤ y.1+3*R ∧ y.1 < o.1+u.1*R+4*R ∧
  o.2+u.2*R ≤ y.2+3*R ∧ y.2 < o.2+u.2*R+4*R

variable {d R n : ℕ} {o : Cell} {S : Finset (Grid.Site d × Grid.Site d)}
  {w : ℕ → Grid.Site d} {l : ℕ}

def LocalLong (o : Cell) (R : ℕ) (u : Cell) (S : Finset (Grid.Site d × Grid.Site d)) :=
  ∃ w : ℕ → Grid.Site d, ∃ l, Chain S w l ∧
    (R:ℝ) ≤ dist (lattice (w 0)) (lattice (w l)) ∧
    ∀ i ≤ l, collar o R u (lattice (w i))

lemma dist_rev (u v : Cell) : dist u v = dist v u := by
  unfold dist; rw [abs_sub_comm,abs_sub_comm (u.2:ℝ)]

lemma dist_sub (u v z : Cell) : dist u v ≤ dist z u + dist z v := by
  rw [dist_rev z u]
  apply max_le
  · exact (abs_sub_le _ (z.1:ℝ) _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (abs_sub_le _ (z.2:ℝ) _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

lemma axis_loc {a x : ℕ} (hR : 0 < R) (h : a ≤ x) :
    a+axis a R x*R ≤ x ∧ x < a+axis a R x*R+R := by
  have h0 := Nat.div_mul_le_self (x-a) R
  have h1 := Nat.lt_mul_div_succ (x-a) hR
  rw [mul_comm R,add_mul,one_mul] at h1
  unfold axis
  omega

lemma close_collar {u v : Cell} (hR : 0 < R)
    (hu : interior o R n u) (hh : dist u v < 2*R) :
    collar o R (cellAt o R u) v := by
  have haxis {a x y : ℕ} (h : a ≤ x) (h' : |(x:ℝ)-y| < 2*R) :
      a+axis a R x*R ≤ y+3*R ∧ y < a+axis a R x*R+4*R := by
    obtain ⟨h₁,h₂⟩ := axis_loc hR h
    obtain ⟨h₃,h₄⟩ := abs_lt.mp h'
    have h₅ : x < y+2*R := by exact_mod_cast (show (x:ℝ) < y+2*R by linarith)
    have h₆ : y < x+2*R := by exact_mod_cast (show (y:ℝ) < x+2*R by linarith)
    omega
  obtain ⟨hx,hy⟩ := max_lt_iff.mp hh
  exact ⟨(haxis hu.1 hx).1,(haxis hu.1 hx).2,haxis hu.2.1 hy⟩

lemma axis_gap {a x y : ℕ} (hR : 0 < R) (hx : a ≤ x) (hy : a ≤ y) :
    |(x:ℝ)-y| ≤ (|(axis a R x:ℝ)-axis a R y|+1)*R := by
  have h0 (x : ℕ) (h : a ≤ x) :
      (a:ℝ)+axis a R x*(R:ℝ) ≤ x ∧ (x:ℝ) < a+axis a R x*(R:ℝ)+R := by
    exact_mod_cast axis_loc hR h
  obtain ⟨h₁,h₂⟩ := h0 x hx
  obtain ⟨h₃,h₄⟩ := h0 y hy
  rw [abs_sub_le_iff]
  constructor
  · linarith [mul_le_mul_of_nonneg_right
      (le_abs_self ((axis a R x:ℝ)-axis a R y)) (Nat.cast_nonneg (α:=ℝ) R)]
  · linarith [mul_le_mul_of_nonneg_right
      (neg_le_abs ((axis a R x:ℝ)-axis a R y)) (Nat.cast_nonneg (α:=ℝ) R)]

lemma cell_gap {u v : Cell} (hR : 0 < R) (hu : interior o R n u)
    (hv : interior o R n v) :
    dist u v ≤ (dist (cellAt o R u) (cellAt o R v)+1)*R := by
  apply max_le
  · apply (axis_gap hR hu.1 hv.1).trans
    exact mul_le_mul_of_nonneg_right (add_le_add (le_max_left _ _) le_rfl) (by positivity)
  · apply (axis_gap hR hu.2.1 hv.2.1).trans
    exact mul_le_mul_of_nonneg_right (add_le_add (le_max_right _ _) le_rfl) (by positivity)

lemma Axis.next {a x : ℕ} (hR : 0 < R) :
    axis a R (x+1) = axis a R x ∨ axis a R (x+1) = axis a R x + 1 := by
  by_cases h : x < a
  · left; unfold axis; rw [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le h.le]
  · unfold axis; rw [show x+1-a=x-a+1 by omega]; exact div_step hR _

lemma Edge.coarse_step {u v : Cell} (h : Edge u v) (hR : 0 < R) (o : Cell) :
    cellAt o R u = cellAt o R v ∨ Edge (cellAt o R u) (cellAt o R v) := by
  induction h with
  | right i j =>
    simp only [cellAt]
    rcases Axis.next (a:=o.1) (x:=i) hR with ht|ht
    · exact Or.inl (by rw [ht])
    · rw [ht]; exact Or.inr (.right _ _)
  | above i j =>
    simp only [cellAt]
    rcases Axis.next (a:=o.2) (x:=j) hR with ht|ht
    · exact Or.inl (by rw [ht])
    · rw [ht]; exact Or.inr (.above _ _)
  | symm _ ih => exact ih.imp Eq.symm Edge.symm

lemma local_of_segment (hw : Chain S w l) {i j : ℕ} (hi : i ≤ l) (hj : j ≤ l)
    (hR : 0 < R) (hu : interior o R n (lattice (w i)))
    (hj' : (R:ℝ) ≤ dist (lattice (w i)) (lattice (w j)))
    (hb : ∀ k, Between i j k → dist (lattice (w i)) (lattice (w k)) < 2*R) :
    LocalLong o R (cellAt o R (lattice (w i))) S := by
  let u := min i j
  let v := max i j
  have huv : u ≤ v := by unfold u v; omega
  refine ⟨fun t => w (u+t),v-u,hw.crop huv (by unfold v; omega),?_,?_⟩
  · dsimp only
    rw [Nat.add_zero,Nat.add_sub_of_le huv]
    rcases le_total i j with h|h
    · simpa [u,v,min_eq_left h,max_eq_right h] using hj'
    · rw [dist_rev]
      simpa [u,v,min_eq_right h,max_eq_left h] using hj'
  · intro k hk
    exact close_collar hR hu (hb _ (by change u ≤ u+k ∧ u+k ≤ v; omega))

lemma chain_forces_local (hS : S ⊆ Grid.bonds d) (hw : Chain S w l)
    (hR : 0 < R) (hd : 4*(R:ℝ) ≤ dist (lattice (w 0)) (lattice (w l)))
    {i : ℕ} (hi : i ≤ l) (hu : interior o R n (lattice (w i))) :
    LocalLong o R (cellAt o R (lattice (w i))) S := by
  let g := fun i => lattice (w i)
  have hm (t : ℕ) (ht : t ≤ l) : g t ∈ Active g l :=
    mem_image.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le ht),rfl⟩
  have hf : ∃ v ∈ Active g l, 2*(R:ℝ) ≤ dist (g i) v := by
    by_cases he : 2*(R:ℝ) ≤ dist (g i) (g 0)
    · exact ⟨_,hm 0 (by omega),he⟩
    exact ⟨_,hm l le_rfl,by change 4*(R:ℝ) ≤ dist (g 0) (g l) at hd
                            linarith [dist_sub (g 0) (g l) (g i)]⟩
  obtain ⟨u,hu',v,hv,he,hv',hb⟩ := (chain_stars hS hw).initial
    (g i) (2*R) (by positivity) (hm i hi) hf
  have he' : lattice (w u) = lattice (w i) := he
  rw [← he'] at hu ⊢
  apply local_of_segment hw hu' hv hR hu
  · rw [he']
    exact le_trans (by linarith [show (1:ℝ) ≤ R by exact_mod_cast hR] :
      (R:ℝ) ≤ 2*(R:ℝ)-1) hv'
  · rw [he']; exact hb

end Debye.Cross
