import DBBondPath

/-! A completely discrete planar intersection lemma. On the rectangle
of *times* of the two paths the comparison of the first coordinate
times the coboundary of the comparison of the second coordinate is
closed if the paths are disjoint. This requires actual nearest-site
paths, not star-adjacent projections of those paths. -/
noncomputable section
open Finset
namespace Debye.Cross.Transverse

def side (i j : ℕ) : ℤ := if i < j then 1 else 0

lemma change {i i' j : ℕ} (h : i ≤ i'+1) (h' : i' ≤ i+1)
    (hp : i ≠ j) (hq : i' ≠ j) : side i j = side i' j := by
  have hi : i < j ↔ i' < j := by omega
  simp only [side,hi]

lemma change' {i j j' : ℕ} (h : j ≤ j'+1) (h' : j' ≤ j+1)
    (hp : i ≠ j) (hq : i ≠ j') : side i j = side i j' := by
  have hi : i < j ↔ i < j' := by omega
  simp only [side,hi]

lemma axis {u v : Cell} (h : Edge u v) : u.1 = v.1 ∨ u.2 = v.2 := by
  induction h with
  | right => exact .inr rfl
  | above => exact .inl rfl
  | symm _ ih => exact ih.imp Eq.symm Eq.symm

def X (a b : Cell) := side a.1 b.1
def Y (a b : Cell) := side a.2 b.2

def same (f : Cell → Cell → ℤ) (a b c d : Cell) :=
  f a c = f a d ∧ f a c = f b c ∧ f a c = f b d

lemma curl {a b c d : Cell} (hw : Edge a b) (hv : Edge c d)
    (h₁ : a ≠ c) (h₂ : b ≠ c) (h₃ : a ≠ d) (h₄ : b ≠ d) :
    same X a b c d ∨ same Y a b c d := by
  obtain ⟨ha,hb,ha',hb'⟩ := hw.adj
  obtain ⟨hc,hd,hc',hd'⟩ := hv.adj
  rcases axis hw with p|p <;> rcases axis hv with q|q
  · left; simp only [same,X,p,q,and_self]
  · by_cases h : a.1 ≠ c.1 ∧ a.1 ≠ d.1
    · left; simp only [same,X,← p,change' hc hd h.1 h.2,and_self]
    · right
      have hn : a.2 ≠ c.2 ∧ b.2 ≠ c.2 := by
        simp only [Ne, Prod.ext_iff] at h₁ h₂ h₃ h₄
        omega
      simp only [same,Y,← q,change ha' hb' hn.1 hn.2,and_self]
  · by_cases h : a.1 ≠ c.1 ∧ b.1 ≠ c.1
    · left; simp only [same,X,← q,change ha hb h.1 h.2,and_self]
    · right
      have hn : a.2 ≠ c.2 ∧ a.2 ≠ d.2 := by
        simp only [Ne, Prod.ext_iff] at h₁ h₂ h₃ h₄
        omega
      simp only [same,Y,← p,change' hc' hd' hn.1 hn.2,and_self]
  · right; simp only [same,Y,p,q,and_self]

def dh (w v : ℕ → Cell) (i j : ℕ) :=
  X (w i) (v j) * (Y (w (i+1)) (v j) - Y (w i) (v j))

def dv (w v : ℕ → Cell) (i j : ℕ) :=
  X (w i) (v j) * (Y (w i) (v (j+1)) - Y (w i) (v j))

lemma closed {w v : ℕ → Cell} {i j : ℕ}
    (hc : same X (w i) (w (i+1)) (v j) (v (j+1)) ∨
      same Y (w i) (w (i+1)) (v j) (v (j+1))) :
    dv w v (i+1) j - dv w v i j = dh w v i (j+1) - dh w v i j := by
  unfold dv dh
  rcases hc with ⟨p,q,_⟩ | ⟨p,q,r⟩
  · rw [← p,← q]
    ring
  · rw [← r,← p,← q]
    ring

theorem meet {w v : ℕ → Cell} {n m : ℕ} {a b c d : ℤ}
    (hw : ∀ i < n, Edge (w i) (w (i+1))) (hv : ∀ j < m, Edge (v j) (v (j+1)))
    (hx : ∀ j ≤ m, X (w 0) (v j) = a ∧ X (w n) (v j) = b)
    (hy : ∀ i ≤ n, Y (w i) (v 0) = c ∧ Y (w i) (v m) = d)
    (hab : b ≠ a) (hcd : d ≠ c) :
    ∃ i ≤ n, ∃ j ≤ m, w i = v j := by
  by_contra! h
  have row (i : ℕ) (hi : i ≤ n) :
      (∑ j ∈ range m, dv w v i j) = a * (d-c) := by
    induction i with
    | zero =>
      have he j (hj : j ∈ range m) :
          dv w v 0 j = a * (Y (w 0) (v (j+1)) - Y (w 0) (v j)) := by
        rw [dv,(hx _ (mem_range.mp hj).le).1]
      rw [sum_congr rfl he, ← mul_sum, sum_range_sub (fun j => Y (w 0) (v j)),
        (hy 0 (by omega)).1,(hy 0 (by omega)).2]
    | succ i ih =>
      rw [← ih (by omega),← sub_eq_zero,← sum_sub_distrib]
      have he j (hj : j ∈ range m) :
          dv w v (i+1) j - dv w v i j = dh w v i (j+1) - dh w v i j := by
        have hj' := mem_range.mp hj
        exact closed (curl (hw i hi) (hv j hj')
          (h i (by omega) j hj'.le) (h (i+1) hi j hj'.le)
          (h i (by omega) (j+1) hj') (h (i+1) hi (j+1) hj'))
      rw [sum_congr rfl he, sum_range_sub (dh w v i)]
      simp only [dh,(hy _ hi).1,(hy _ hi).2,(hy i (by omega)).1,(hy i (by omega)).2,
        sub_self,mul_zero]
  have H := row n le_rfl
  have he j (hj : j ∈ range m) :
      dv w v n j = b * (Y (w n) (v (j+1)) - Y (w n) (v j)) := by
    rw [dv,(hx _ (mem_range.mp hj).le).2]
  rw [sum_congr rfl he,← mul_sum,sum_range_sub (fun j => Y (w n) (v j)),
    (hy n le_rfl).1,(hy n le_rfl).2] at H
  exact hab (mul_right_cancel₀ (sub_ne_zero.mpr hcd) H)

end Debye.Cross.Transverse
