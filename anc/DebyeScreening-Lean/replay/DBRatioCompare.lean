import DBRatioReplica
open MeasureTheory Finset

noncomputable section
namespace Debye
variable {Ω : Type} [AddCommGroup Ω] [MeasurableSpace Ω] {μ : Measure Ω}
  [SigmaFinite μ] {ι : Type} [Fintype ι]

/-- Pass from the positivity of the pullback to a comparison of
four unnormalized Lebesgue (or mixed counting/Lebesgue) integrals. -/
theorem Replica.cross (rep : Replica μ)
    {a b d e : Ω → ℝ}
    (ma : Measurable a) (mb : Measurable b) (md : Measurable d) (me : Measurable e)
    (ia : Integrable a μ) (ib : Integrable b μ) (id : Integrable d μ) (ie : Integrable e μ)
    (test : ∀ c, KernelPSD (fun u v => a (c + u + v) * d (u-v) - b (c + u + v) * e (u-v))) :
    (∫ x, b x ∂μ) * (∫ x, e x ∂μ) ≤ (∫ x, a x ∂μ) * (∫ x, d x ∂μ) := by
  have h := rep (fun z => a z.1 * d z.2 - b z.1 * e z.2)
    (by fun_prop) ((ia.mul_prod id).sub (ib.mul_prod ie)) test
  rw [integral_sub (ia.mul_prod id) (ib.mul_prod ie), integral_prod_mul, integral_prod_mul] at h
  exact sub_nonneg.mp h

namespace Aligned

variable (A : Aligned ι) (T : Ω →+ (ι → ℝ)) (y θ : ι → ℝ)

/-- The unnormalized fibre over the data y. A fixed choice of the
right inverse maps observations to the ambient translation y. T is the
sum of a parametrization of the kernel and the lattice displacement. -/
def fiber (x : Ω) : ℝ := A.weight θ (y + T x)
def mass (μ : Measure Ω) : ℝ := ∫ x, A.fiber T y θ x ∂μ

omit [MeasurableSpace Ω] in
lemma fiber_pos (x : Ω) : 0 < A.fiber T y θ x := A.pos _ _

lemma fiber_meas (mT : Measurable T) : Measurable (A.fiber T y θ) :=
  (A.continuous θ).measurable.comp (measurable_const.add mT)

omit [MeasurableSpace Ω] [Fintype ι] in
lemma fiber_plus (c u v : Ω) :
    y + T (c + u + v) = ((2 : ℝ)⁻¹ • (y + T c) + T u) +
      ((2 : ℝ)⁻¹ • (y + T c) + T v) := by
  ext i
  simp only [map_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [MeasurableSpace Ω] [Fintype ι] in
lemma fiber_minus (c u v : Ω) :
    0 + T (u - v) = ((2 : ℝ)⁻¹ • (y + T c) + T u) -
      ((2 : ℝ)⁻¹ • (y + T c) + T v) := by
  rw [map_sub, zero_add, add_sub_add_left_eq_sub]

omit [SigmaFinite μ] in
lemma increased_int {s : ℝ} (hs : 0 ≤ s) (L : (ι → ℝ) →ₗ[ℝ] ℝ)
    (mT : Measurable T) (hi : Integrable (A.fiber T y θ) μ) :
    Integrable ((A.increase s hs L).fiber T y θ) μ := by
  apply hi.mono' ((A.increase s hs L).fiber_meas T y θ mT).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos ((A.increase s hs L).fiber_pos T y θ x), fiber,
    increased_weight]
  exact mul_le_of_le_one_right (A.pos _ _).le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg _)))

/-- Rank-one precision comparison, before cancellation of a common
normalizer. This works also for arbitrary shifts of the cosine phases. -/
theorem cross_precision (rep : Replica μ)
    (mT : Measurable T) (hi : Integrable (A.fiber T y θ) μ)
    (h0 : Integrable (A.fiber T 0 0) μ) {s : ℝ} (hs : 0 ≤ s)
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) :
    (A.increase s hs L).mass T y θ μ * A.mass T 0 0 μ ≤
      A.mass T y θ μ * (A.increase s hs L).mass T 0 0 μ := by
  apply rep.cross (A.fiber_meas T y θ mT) ((A.increase s hs L).fiber_meas T y θ mT)
    ((A.increase s hs L).fiber_meas T 0 0 mT) (A.fiber_meas T 0 0 mT)
    hi (A.increased_int T y θ hs L mT hi) (A.increased_int T 0 0 hs L mT h0) h0
  intro c
  let Y (u : Ω) := (2 : ℝ)⁻¹ • (y + T c) + T u
  have h := (A.replica_psd Y θ).precision hs (fun u => L (Y u))
  convert h using 1
  funext u v
  simp only [fiber, increased_weight, fiber_plus T y c u v, fiber_minus T y c u v, Y]
  rw [map_add L, map_sub L]
  ring

omit [SigmaFinite μ] in
theorem mass_pos [NeZero μ] (hi : Integrable (A.fiber T y θ) μ) :
    0 < A.mass T y θ μ := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (A.fiber_pos T y θ x).le) hi).mpr
  rw [show Function.support (A.fiber T y θ) = Set.univ from
    Set.eq_univ_of_forall fun x => (A.fiber_pos T y θ x).ne']
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

/-- (2.2) for translated linear observations with arbitrary independent
cosine shifts; the two densities in either ratio have the same coarea factor. -/
theorem precision [NeZero μ] (rep : Replica μ)
    (mT : Measurable T) (hi : Integrable (A.fiber T y θ) μ)
    (h0 : Integrable (A.fiber T 0 0) μ) {s : ℝ} (hs : 0 ≤ s)
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) :
    (A.increase s hs L).mass T y θ μ / (A.increase s hs L).mass T 0 0 μ ≤
      A.mass T y θ μ / A.mass T 0 0 μ := by
  exact (div_le_div_iff₀
    ((A.increase s hs L).mass_pos T 0 0 (A.increased_int T 0 0 hs L mT h0))
    (A.mass_pos T 0 0 h0)).mpr (A.cross_precision T y θ rep mT hi h0 hs L)

end Aligned
end Debye
