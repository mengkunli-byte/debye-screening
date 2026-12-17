import DBPlasmaVitali
/-! Vitali transfer with a moving almost-measurable integrand and a fixed
bounded Borel multiplier. A single exponent strictly larger than one suffices. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Grid

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem weighted_vitali {F : ℕ → X → ℂ} {g v : X → ℂ} {r B L : ℝ} (hr : 1 < r)
    (hv : Measurable v) (hL : ∀ x, ‖v x‖ ≤ L) (hL0 : 0 ≤ L)
    (hF : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ ∧
      Integrable (fun x => ‖F n x‖^r) μ ∧ (∫ x, ‖F n x‖^r ∂μ) ≤ B)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, v x * F n x ∂μ) atTop (𝓝 (∫ x, v x * g x ∂μ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hF
  rw [← tendsto_add_atTop_iff_nat N]
  let A (n : ℕ) := hN (n+N) (by omega)
  let U (n : ℕ) := (A n).1.mk (F (n+N))
  have hU (n) : Measurable (U n) := (A n).1.measurable_mk
  have he (n) : F (n+N) =ᵐ[μ] U n := (A n).1.ae_eq_mk
  let H (n : ℕ) := fun x => v x * U n x
  have hm (n) : Measurable (H n) := hv.mul (hU _)
  have hp (n) : Integrable (fun x => ‖H n x‖^r) μ ∧
      (∫ x, ‖H n x‖^r ∂μ) ≤ L^r * B := by
    have hi := (A n).2.1.const_mul (L^r)
    have hb : ∀ᵐ x ∂μ, ‖H n x‖^r ≤ L^r * ‖F (n+N) x‖^r := by
      filter_upwards [he n] with x hx
      rw [hx, show H n x = _ from rfl, norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (hL _) (zero_le_one.trans hr.le))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hj : Integrable (fun x => ‖H n x‖^r) μ := by
      apply hi.mono' ((hm n).norm.pow_const r).aestronglyMeasurable
      filter_upwards [hb] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hx
    refine ⟨hj, (integral_mono_ae hj hi hb).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (A n).2.2 (Real.rpow_nonneg hL0 _)
  have hi (n) : Integrable (H n) μ := by
    apply ((integrable_const (μ:=μ) (1:ℝ)).add (hp n).1).mono' (hm n).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖H n x‖ ≤ 1 + ‖H n x‖^r
      rcases le_total ‖H n x‖ 1 with h|h
      · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
      · exact (Real.self_le_rpow_of_one_le h hr.le).trans (le_add_of_nonneg_left zero_le_one)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 (v x * g x)) := by
    filter_upwards [ae_all_iff.mpr he,hg] with x hx hx'
    refine ((tendsto_add_atTop_iff_nat N |>.mpr hx').const_mul (v x)).congr ?_
    intro n
    exact congrArg (v x * ·) (hx n)
  apply (Plasma.vitali hr hm hi (fun n => (hp n).1) (fun n => (hp n).2) ht).2.congr
  intro n
  exact integral_congr_ae ((he n).symm.mono fun _ h => congrArg (_ * ·) h)
end Debye.Grid
