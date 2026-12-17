import DBStripTrial

/-! A single diameter event implies a certified horizontal event for
one of the two orderings. The projected square is independent of mesh. -/

open Finset MeasureTheory Filter
noncomputable section
namespace Debye.Cross
open Grid RealBox

variable {s r N : ℕ} {β z bK : ℝ}

def unitZone (s : ℕ) := Ico (21*s) (28*s) ×ˢ Ico (21*s) (28*s)

lemma unitZone_wide (r : ℕ) : Wide (unitZone (4*r)) 112 r := by
  constructor
  · simp only [unitZone,card_product,Nat.card_Ico,show 28*(4*r)-21*(4*r)=28*r by omega]
    push_cast
    nlinarith [sq_nonneg (r:ℝ)]
  · intro x hx
    simp only [unitZone,mem_product,mem_Ico] at hx
    omega

lemma unitZone_axis (hN : 0 < N) {k : ℕ}
    (h₁ : 24*(s*N) ≤ k + 3*(s*N)) (h₂ : k < 24*(s*N)+4*(s*N)) :
    axis 0 N k ∈ Ico (21*s) (28*s) := by
  rw [mem_Ico,axis,Nat.sub_zero,Nat.le_div_iff_mul_le hN,Nat.div_lt_iff_lt_mul hN,
    mul_assoc,mul_assoc]
  omega

lemma unitZone_cell (hN : 0 < N) (b : Bool) {i : Site (side (s*N))}
    (h : collar (inner (s*N)) (s*N) (0,0) (lattice i)) :
    project b N i ∈ unitZone s := by
  simp only [collar,inner,zero_mul,add_zero] at h
  have hu := unitZone_axis hN h.1 h.2.1
  have hv := unitZone_axis hN h.2.2.1 h.2.2.2
  cases b
  · exact mem_product.mpr ⟨hu,hv⟩
  · exact mem_product.mpr ⟨hv,hu⟩

lemma projected_axis (hN : 0 < N) (hr : 0 < r) {i j : ℕ}
    (h : ((4*r*N:ℕ):ℝ) ≤ |(i:ℝ)-j|) :
    axis 0 N i + 2*r ≤ axis 0 N j ∨ axis 0 N j + 2*r ≤ axis 0 N i := by
  have hh := h.trans (axis_gap hN (Nat.zero_le _) (Nat.zero_le _))
  rw [Nat.cast_mul] at hh
  have he := (mul_le_mul_iff_left₀ (show (0:ℝ)<N by exact_mod_cast hN)).mp hh
  have h₂ : 2*(r:ℝ) ≤ |(axis 0 N i:ℝ)-axis 0 N j| := by
    push_cast at he
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rcases le_total (axis 0 N i:ℝ) (axis 0 N j:ℝ) with ht|ht
  · rw [abs_of_nonpos (sub_nonpos.mpr ht)] at h₂
    left
    exact_mod_cast (show (axis 0 N i:ℝ)+2*r ≤ axis 0 N j by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)] at h₂
    right
    exact_mod_cast (show (axis 0 N j:ℝ)+2*r ≤ axis 0 N i by linarith)

def traverse (r N : ℕ) (b : Bool) : Set (Mark (Site (side (4*r*N)))) :=
  {ω | ω.2 ⊆ Grid.bonds (side (4*r*N)) ∧
    ∃ w : ℕ → Site (side (4*r*N)), ∃ l, Chain ω.2 w l ∧
      (∀ i ≤ l, project b N (w i) ∈ unitZone (4*r)) ∧
      ((project b N (w 0)).1 + 2*r ≤ (project b N (w l)).1 ∨
        (project b N (w l)).1 + 2*r ≤ (project b N (w 0)).1)}

lemma two_directions (hN : 0 < N) (hr : 0 < r) :
    spanEvent (massive β z bK (4*r) N) (inner (4*r*N)) (4*r*N) (0,0) ⊆
      traverse r N false ∪ traverse r N true := by
  rintro ω ⟨hs,w,l,hw,hd,hc⟩
  rcases le_max_iff.mp hd with h|h
  · exact Or.inl ⟨hs,w,l,hw,fun i hi => unitZone_cell hN false (hc i hi),projected_axis hN hr h⟩
  · exact Or.inr ⟨hs,w,l,hw,fun i hi => unitZone_cell hN true (hc i hi),projected_axis hN hr h⟩

lemma traverse_path {b : Bool} (hN : 0 < N) {η : ℝ}
    {ω : Mark (Site (side (4*r*N)))} (h : ω ∈ traverse r N b) :
    ∃ w n, PathOver (hitsPair (massive β z bK (4*r) N) b N) (unitZone (4*r))
        (stripEvent (side (4*r*N)) b N η) η ω w n ∧
      ∃ u ∈ Active w n, ∃ v ∈ Active w n, u.1+2*r ≤ v.1 := by
  obtain ⟨hs,w,l,hw,hc,hd⟩ := h
  let f := fun i => project b N (w i)
  have hi (i) (hi : i ≤ l) : f i ∈ Active f l :=
    mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩
  refine ⟨f,l,actual_path _ rfl hN hs hw hc,?_⟩
  rcases hd with hd|hd
  · exact ⟨_,hi 0 (Nat.zero_le _),_,hi l le_rfl,hd⟩
  · exact ⟨_,hi l le_rfl,_,hi 0 (Nat.zero_le _),hd⟩

end Debye.Cross
