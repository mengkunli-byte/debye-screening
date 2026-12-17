import DBHarmonicShell
open Finset
noncomputable section
namespace Debye.Grid
open Shell
variable {n m r : ℕ}


lemma shell_comm (i j:Site n) : shellIdx i j = shellIdx j i := by
  simp only [shellIdx,Nat.dist, add_comm]

lemma shell_tri (i j k:Site n) : shellIdx i k ≤ shellIdx i j + shellIdx j k := by
  have h (a b c : ℕ) : Nat.dist a c ≤ Nat.dist a b + Nat.dist b c := by
    unfold Nat.dist; omega
  exact max_le ((h _ j.1.val _).trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((h _ j.2.val _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Largest needed closed square can be moved away from a wall instead of
reflecting any coordinate. -/
def spanSide (n r:ℕ) := min n (2*r+1)
def spanStart (r:ℕ) (i:Fin n) := min (i.val-r) (n-spanSide n r)
def spanSlot (r:ℕ) (i:Site n) : Site (spanSide n r) ↪ Site n where
  toFun x := (⟨x.1.val+spanStart r i.1, by
      unfold spanStart; unfold spanSide at *; omega⟩,
    ⟨x.2.val+spanStart r i.2, by
      unfold spanStart; unfold spanSide at *; omega⟩)
  inj' := by intro i j h; simpa [Prod.ext_iff,Fin.ext_iff] using h

@[simp] lemma spanX (i:Site n) (j:Site (spanSide n r)) :
    (spanSlot r i j).1.val = j.1.val + spanStart r i.1 := rfl
@[simp] lemma spanY (i:Site n) (j:Site (spanSide n r)) :
    (spanSlot r i j).2.val = j.2.val + spanStart r i.2 := rfl

lemma span_member (i j:Site n) (h:shellIdx i j ≤ r) : j ∈ Set.range (spanSlot r i) := by
  have hx : ∀ a b : Fin n, Nat.dist a.val b.val ≤ r →
      (spanStart r a ≤ b.val ∧ b.val - spanStart r a < spanSide n r) := by
    unfold spanStart spanSide Nat.dist; intros; omega
  obtain ⟨h1,h2⟩ := max_le_iff.mp h
  obtain ⟨h3,h4⟩ := hx _ _ h1
  obtain ⟨h5,h6⟩ := hx _ _ h2
  refine ⟨(⟨_,h4⟩,⟨_,h6⟩),?_⟩
  exact Prod.ext (Fin.ext (Nat.sub_add_cancel h3)) (Fin.ext (Nat.sub_add_cancel h5))

lemma span_near (i:Site n) (j : Site (spanSide n r)) :
    shellIdx i (spanSlot r i j) ≤ 2*r := by
  have hx (z : Fin n) (h : Fin (spanSide n r)) :
      Nat.dist z.val (h.val + spanStart r z) ≤ 2*r := by
    unfold Nat.dist spanStart
    have hz := h.isLt
    unfold spanSide at *
    omega
  simp only [shellIdx,spanX,spanY]
  exact max_le (hx _ _) (hx _ _)

lemma span_step (i:Site n) {x y:Site (spanSide n r)} :
    step (spanSlot r i x) (spanSlot r i y) ↔ step x y := by
  simp only [step,spanX,spanY]
  omega

def window (i:Site n) (r:ℕ) (x:Heights n) := x ∘ spanSlot r i

lemma span_energy (i:Site n) (r:ℕ) (x:Heights n) :
    grad (window i r x) ≤
      ∑ e ∈ (bonds n).filter (fun e => shellIdx i e.1 ≤ 2*r), diffCost x e := by
  change (∑ e ∈ bonds (spanSide n r),diffCost x (spanSlot r i e.1,spanSlot r i e.2)) ≤ _
  refine cost_inj (t:=bonds (spanSide n r)) x (fun e => (spanSlot r i e.1,spanSlot r i e.2)) ?_ ?_
  · intro e he
    exact mem_filter.mpr ⟨(mem_bonds _).mpr
      ((span_step _).mpr ((mem_bonds _).mp he)),span_near _ _⟩
  · intro p _ q _ h
    exact Prod.ext ((spanSlot r i).injective (congrArg Prod.fst h))
      ((spanSlot r i).injective (congrArg Prod.snd h))

lemma tail_sum (g:Heights n) (hg:∀ u, 0 ≤ g u) :
    (∑ e ∈ bonds n, g e.1) ≤ 2 * ∑ i, g i := by
  unfold bonds
  rw [sum_filter, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter]
  change (∑ _j ∈ univ.filter (fun j:Site n => step i j), g i) ≤ _
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg i)
  norm_cast
  let f : Site n → Bool := fun j => decide (i.1.val+1 = j.1.val)
  have hi : Set.InjOn f ↑(univ.filter (fun j:Site n => step i j)) := by
    intro p hp q hq h
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    simp only [f,decide_eq_decide] at h
    simp only [Prod.ext_iff,Fin.ext_iff]
    unfold step at *
    omega
  exact le_trans (card_le_card_of_injOn f (fun _ _ => mem_univ _) hi) (by simp)

lemma span_sum (i:Site n) (r:ℕ) (g : Heights n) (hg:∀ j,0≤g j) :
    (∑ j ∈ univ.filter (fun j => shellIdx i j ≤ r),g j) ≤ ∑ u,g (spanSlot r i u) := by
  rw [←sum_map univ (spanSlot r i) g]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hg y)
  intro j hj
  obtain ⟨x,rfl⟩ := span_member i j (mem_filter.mp hj).2
  exact mem_map.mpr ⟨x,mem_univ _,rfl⟩

end Debye.Grid

