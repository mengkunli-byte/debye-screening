import DBRatioCompare

open MeasureTheory Finset
noncomputable section
namespace Debye.Aligned

variable {Ω : Type} [AddCommGroup Ω] [MeasurableSpace Ω] {μ : Measure Ω}
  [SigmaFinite μ] {ι : Type} [Fintype ι]
  (A : Aligned ι) (T : Ω →+ (ι → ℝ)) (y θ : ι → ℝ)

def risk (L : (ι → ℝ) →ₗ[ℝ] ℝ) (m : ℝ) (x : Ω) : ℝ :=
  A.fiber T y θ x * (L (y + T x) - m)^2

lemma risk_meas (mT : Measurable T) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (m : ℝ) :
    Measurable (A.risk T y θ L m) :=
  (A.fiber_meas T y θ mT).mul (((L.continuous_of_finiteDimensional.measurable.comp
    (measurable_const.add mT)).sub measurable_const).pow_const 2)

/-- The true comparison is for the error about an arbitrary centre m:
the minimum error among all posterior means and all translations
is attained at the aligned, zero-observation fibre. -/
theorem cross_risk (rep : Replica μ) (mT : Measurable T)
    (hi : Integrable (A.fiber T y θ) μ) (h0 : Integrable (A.fiber T 0 0) μ)
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) (m : ℝ)
    (ri : Integrable (A.risk T y θ L m) μ) (r0 : Integrable (A.risk T 0 0 L 0) μ) :
    A.mass T y θ μ * (∫ x, A.risk T 0 0 L 0 x ∂μ) ≤
      (∫ x, A.risk T y θ L m x ∂μ) * A.mass T 0 0 μ := by
  apply rep.cross (A.risk_meas T y θ mT L m) (A.fiber_meas T y θ mT)
    (A.fiber_meas T 0 0 mT) (A.risk_meas T 0 0 mT L 0) ri hi h0 r0
  intro c
  let Y (u : Ω) := (2 : ℝ)⁻¹ • (y + T c) + T u
  have h := (A.replica_psd Y θ).diag (fun u => 2 * L (Y u) - m)
  convert h using 1
  funext u v
  simp only [risk, fiber, fiber_plus T y c u v, fiber_minus T y c u v, Y]
  rw [map_add L, map_sub L]
  ring

theorem zero_optimal [NeZero μ] (rep : Replica μ) (mT : Measurable T)
    (hi : Integrable (A.fiber T y θ) μ) (h0 : Integrable (A.fiber T 0 0) μ)
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) (m : ℝ)
    (ri : Integrable (A.risk T y θ L m) μ) (r0 : Integrable (A.risk T 0 0 L 0) μ) :
    (∫ x, A.risk T 0 0 L 0 x ∂μ) / A.mass T 0 0 μ ≤
      (∫ x, A.risk T y θ L m x ∂μ) / A.mass T y θ μ := by
  rw [div_le_div_iff₀ (A.mass_pos T 0 0 h0) (A.mass_pos T y θ hi), mul_comm]
  exact A.cross_risk T y θ rep mT hi h0 L m ri r0

/-- Mixtures are taken before normalisation: no uniform lower bound on
the density of a particular observation is needed. -/
theorem prior_risk {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (rep : Replica μ) (mT : Measurable T)
    (h0 : Integrable (A.fiber T 0 0) μ) (L : (ι → ℝ) →ₗ[ℝ] ℝ)
    (r0 : Integrable (A.risk T 0 0 L 0) μ)
    (z φ : Y → ι → ℝ) (est : Y → ℝ)
    (hi : ∀ u, Integrable (A.fiber T (z u) (φ u)) μ)
    (ri : ∀ u, Integrable (A.risk T (z u) (φ u) L (est u)) μ)
    (hz : Integrable (fun u => A.mass T (z u) (φ u) μ) ν)
    (hr : Integrable (fun u => ∫ x, A.risk T (z u) (φ u) L (est u) x ∂μ) ν) :
    (∫ u, A.mass T (z u) (φ u) μ ∂ν) * (∫ x, A.risk T 0 0 L 0 x ∂μ) ≤
      (∫ u, ∫ x, A.risk T (z u) (φ u) L (est u) x ∂μ ∂ν) * A.mass T 0 0 μ := by
  rw [← integral_mul_const, ← integral_mul_const]
  exact integral_mono (hz.mul_const _) (hr.mul_const _)
    (fun u => A.cross_risk T (z u) (φ u) rep mT (hi u) h0 L (est u) (ri u) r0)

end Debye.Aligned
