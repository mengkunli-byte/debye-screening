import DBRatioBase
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory

namespace Debye
noncomputable section

/-- The precise power of two is immaterial; the same positive Jacobian
appears in both sides of all replica inequalities. -/
theorem halfReal (ι : Type) [Fintype ι] : ∃ J : ℝ, 0 < J ∧
    ∀ F : ((ι → ℝ) × (ι → ℝ)) → ℝ, Integrable F →
      Integrable (fun z : (ι → ℝ) × (ι → ℝ) => F (z.1 + z.2, z.1 - z.2)) ∧
      (∫ z, F z) = J * ∫ z : (ι → ℝ) × (ι → ℝ), F (z.1 + z.2, z.1 - z.2) := by
  let T : ((ι → ℝ) × (ι → ℝ)) ≃ₗ[ℝ] ((ι → ℝ) × (ι → ℝ)) := {
    toFun := fun z => (z.1 + z.2, z.1 - z.2)
    invFun := fun z => (fun i => (z.1 i + z.2 i)/2, fun i => (z.1 i - z.2 i)/2)
    map_add' := by intro x y; ext i <;> simp <;> ring
    map_smul' := by intro t x; ext i <;> simp; ring
    left_inv := by intro z; ext i <;> simp
    right_inv := by intro z; ext i <;> simp <;> ring }
  let t : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ((ι → ℝ) × (ι → ℝ)) := T.toLinearMap
  let c : ℝ := |(LinearMap.det t)⁻¹|
  have hc : 0 < c := abs_pos.mpr (inv_ne_zero T.isUnit_det'.ne_zero)
  have hm := (t.continuous_of_finiteDimensional.measurable.aemeasurable (μ := volume))
  have hpi : (volume : Measure (ι → ℝ)).IsAddHaarMeasure := inferInstance
  have hprod : ((volume : Measure (ι → ℝ)).prod (volume : Measure (ι → ℝ))).IsAddHaarMeasure := inferInstance
  have he : Measure.map t volume = ENNReal.ofReal c • (volume : Measure ((ι → ℝ) × (ι → ℝ))) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar ((volume : Measure (ι → ℝ)).prod (volume : Measure (ι → ℝ))) T.isUnit_det'.ne_zero
  refine ⟨c⁻¹, inv_pos.mpr hc, fun F hi => ?_⟩
  have hi' : Integrable F (Measure.map t volume) := by
    rw [he]; exact hi.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(integrable_map_measure hi'.aestronglyMeasurable hm).mp hi', ?_⟩
  change (∫ z, F z) = c⁻¹ * ∫ z : ((ι → ℝ) × (ι → ℝ)), F (t z)
  rw [← integral_map hm hi'.aestronglyMeasurable, he, integral_smul_measure,
      ENNReal.toReal_ofReal hc.le, smul_eq_mul, inv_mul_cancel_left₀ hc.ne']

end
end Debye
