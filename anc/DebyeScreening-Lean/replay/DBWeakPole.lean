import DBSmComm

/-! The dual of the massless mesh form sees the truncated fundamental
solution as a point mass minus an ordinary smooth density, up to o(1). -/
open MeasureTheory Finset Filter Topology Real
noncomputable section
namespace Debye.GreenCut
open Grid Radial
variable {q : Square} {x : Plane} {R d : ℝ} {p : ∀ N, Row q N}
variable (C : GreenCut x R)

lemma bracket_limit (hx : x ∈ q.core R) (hp : tracks q x p) (hd : 0 < d) (b : Wall)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ u : Heights (order q N),
    |bracket (C.χd q N) (kernelAt (mesh N) (p N)) (centerAt b u) -
       2*π * ∑ i, testArray q N C.g i * centerAt b u i| ≤
         ε * (1 + (box (order q N) d 0 0 b).q u) := by
  obtain ⟨D,hD,hdiff⟩ := bounded_Δ C.χ (C.χ_support.trans (support_ball hx))
  obtain ⟨M,hM,hgrad⟩ := bounded_grad q C.χ
  obtain ⟨A,hA,habs⟩ := mass_abs (q:=q) hd b
  have hk : 0 < stiffness d := by unfold stiffness; positivity
  let B := (D+1)*A + M + (stiffness d)⁻¹
  have hB : 0 < B := by unfold B; positivity
  let τ := ε / B
  have ht : 0 < τ := div_pos hε hB
  filter_upwards [hdiff,hgrad,habs,C.smooth_bracket hx ht,
                  C.touch_small hp ht] with N hdif hg hm hs hu u
  let v := centerAt b u
  let a := (box (order q N) d 0 0 b).q u
  have ha : 0 ≤ a := mesh_q_nonneg hd b u
  have hv : Shell.grad v ≤ (stiffness d)⁻¹ * a := by
    unfold a
    rw [← center_q d b u,cost_decomp,inv_mul_cancel_left₀ hk.ne']
    exact le_add_of_nonneg_left (rim_nonneg _ _)
  have h₀ : |bracket (C.χd q N) (kernelAt (mesh N) (p N)) v -
      bracket (C.χd q N) (C.Ld q N) v| ≤
      τ * (D * mesh N ^2 * (∑ i, |v i|) + Shell.grad (C.χd q N) + Shell.grad v) := by
    rw [bracket_sub]
    exact local_bracket ht.le hu hdif v
  apply (abs_sub_le _ (bracket (C.χd q N) (C.Ld q N) v) _).trans
  refine (add_le_add h₀ (hs v)).trans ?_
  rw [←mul_add,show ε=τ*B by exact (div_mul_cancel₀ ε hB.ne').symm,mul_assoc τ B]
  apply mul_le_mul_of_nonneg_left _ ht.le
  have hm' : mesh N ^2 * ∑ i,|v i| ≤ A*(1+a) := hm u
  change Shell.grad (C.χd q N) ≤ M at hg
  change _ ≤ B*(1+a)
  unfold B
  linarith only [mul_le_mul_of_nonneg_left hm' (show 0 ≤ D+1 by positivity), hg, hv,
    mul_nonneg hM.le ha, inv_nonneg.mpr hk.le]

lemma Td_wall (hx : x ∈ q.core R) (p : ∀ N, Row q N) :
    ∀ᶠ N in atTop, ∀ i, groundedEnds i ≠ 0 → C.Td q N (p N) i = 0 := by
  filter_upwards [C.χd_wall hx] with N h i hi
  rw [Td,Pi.mul_apply,h i hi,zero_mul]

lemma Td_weak (hx : x ∈ q.core R) (hp : tracks q x p) (hd : 0 < d) (b : Wall)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ u : Heights (order q N),
    |centerAt b u (p N) - 2*d*(box (order q N) d 0 0 b).polar (C.Td q N (p N)) u -
       ∑ i, testArray q N C.g i * centerAt b u i| ≤
         ε * (1 + (box (order q N) d 0 0 b).q u) := by
  have hπ : 0 < 2*π := by positivity
  filter_upwards [C.bracket_limit hx hp hd b (mul_pos hπ hε),C.Td_wall hx p,
    C.χd_top hp,C.χd_wall hx] with N h hT ht hw u
  rw [← polar_center b d,form_grid hT]
  have hs := h u
  rw [bracket,kernelAt_weak _ _ _ _ hw ht] at hs
  apply le_of_mul_le_mul_left _ hπ
  rw [←abs_of_pos hπ, ←abs_mul,abs_of_pos hπ]
  convert hs using 1
  · congr 1
    unfold stiffness Td
    field_simp
    ring
  · ring

end Debye.GreenCut
