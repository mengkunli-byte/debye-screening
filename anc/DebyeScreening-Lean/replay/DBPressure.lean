import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open MeasureTheory Filter Topology
noncomputable section
namespace Debye

namespace Pressure

/-- The support of an independent centered difference has positive mass near zero.
This form only asks for the more elementary comparison of the two ball probabilities. -/
theorem diff_small_ball {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (h : ∀ r : ℝ, 0 < r →
      (μ.prod μ) {z | dist z.1 z.2 < r} ≤ μ (Metric.ball (0 : X) r))
    {r : ℝ} (hr : 0 < r) :
    0 < μ.real (Metric.ball (0 : X) r) := by
  obtain ⟨z, hz⟩ := (show ∀ᵐ z ∂μ, z ∈ μ.support from Measure.support_mem_ae).exists
  have hpos := (Measure.mem_support_iff_forall z).1 hz _ (Metric.ball_mem_nhds z (half_pos hr))
  have hsub : Metric.ball z (r/2) ×ˢ Metric.ball z (r/2) ⊆
      {w : X × X | dist w.1 w.2 < r} := by
    intro w hw
    have h1 := Metric.mem_ball.mp hw.1
    have h2 := Metric.mem_ball.mp hw.2
    change dist w.1 w.2 < r
    rw [dist_comm] at h2
    linarith [dist_triangle w.1 z w.2]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ ((measure_mono hsub).trans (h r hr))
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos hpos.ne' hpos.ne'

/-- Positive probability of arbitrarily small balls about 0 for a centered
Gaussian, including singular laws on infinite-dimensional separable Banach spaces. -/
theorem gaussian_small_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (μ : Measure X) [ProbabilityTheory.IsGaussian μ]
    (hc : (∫ x, x ∂μ) = 0)
    {r : ℝ} (hr : 0 < r) : 0 < μ.real (Metric.ball (0 : X) r) := by
  refine diff_small_ball μ ?_ hr
  intro s _
  let θ := -(Real.pi / 4)
  have hrot := ProbabilityTheory.IsGaussian.map_rotation_eq_self (μ := μ) hc θ
  let S := Metric.ball (0 : X) s ×ˢ (Set.univ : Set X)
  have hmeas : MeasurableSet S := measurableSet_ball.prod MeasurableSet.univ
  have he : (μ.prod μ) ((ContinuousLinearMap.rotation θ) ⁻¹' S) = μ (Metric.ball (0 : X) s) := by
    rw [← Measure.map_apply (ContinuousLinearMap.measurable _) hmeas, hrot]
    simp [S, Measure.prod_prod]
  rw [← he]
  apply measure_mono
  intro z hz
  refine ⟨?_, Set.mem_univ _⟩
  rw [Metric.mem_ball, dist_eq_norm]
  change dist z.1 z.2 < s at hz
  rw [ContinuousLinearMap.rotation_apply, sub_zero]
  simp only [θ, Real.cos_neg, Real.sin_neg, Real.sin_pi_div_four,
    Real.cos_pi_div_four, neg_smul, ← sub_eq_add_neg, ← smul_sub, norm_smul]
  rw [dist_eq_norm] at hz
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (show ‖Real.sqrt 2 / 2‖ ≤ 1 by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])).trans_lt hz

/-- A one-sided Gibbs lower bound on any positive-measure event. -/
theorem event_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ f x) {E : Set Ω} (hE : MeasurableSet E)
    (a : ℝ) (h : ∀ x ∈ E, a ≤ f x) : μ.real E * a ≤ ∫ x, f x ∂μ := by
  rw [← smul_eq_mul, ← setIntegral_const]
  refine (setIntegral_mono_on (integrable_const a).integrableOn hf.integrableOn hE h).trans ?_
  exact setIntegral_le_integral hf hn

/-- Small-ball bounds at every fixed tolerance suffice: no determinant estimate
and no rate of decrease of the mass of the balls is needed. -/
theorem gap_tendsto {g : ℝ → ℝ} (hg : ∀ R, 1 ≤ R → 0 ≤ g R)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ R, 1 ≤ R → c * Real.exp (-(ε * R^2)) ≤ Real.exp (-(g R * R^2))) :
    Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c, hc, hcb⟩ := hb (ε/2) (half_pos hε)
  have hl : Tendsto (fun R : ℝ => -Real.log c / R^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl.eventually (gt_mem_nhds (half_pos hε))]
    with R hR hr
  have hp : 0 < R^2 := sq_pos_of_pos (by linarith : (0 : ℝ) < R)
  have hh := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (hcb R hR)
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg R hR)]
  exact (mul_lt_mul_iff_left₀ hp).mp (by linarith [(div_lt_iff₀ hp).mp hr])

/-- d is half of the Coulomb coupling; the box variable R is the side length.
g is the area-normalized log of the Dirichlet to Neumann partition ratio.
m is the difference of the spatial means of the two one-point functions.
These deductions require neither the surface rate nor the existence of pressure. -/
structure Comparison (d : ℝ) (g m : ℝ → ℝ → ℝ) : Prop where
  dim0 : 0 < d
  dim1 : d < 1
  ordered : ∀ R, 0 < R → ∀ u, 0 < u → 0 ≤ g R u
  means : ∀ R, 0 < R → ∀ u, 0 < u → 0 ≤ m R u
  diff : ∀ R, 0 < R → ∀ u, 0 < u → HasDerivAt (g R) (m R u) u
  nested : ∀ r R, 0 < r → r ≤ R → ∀ u, 0 < u → m R u ≤ m r u
  dilate : ∀ R, 0 < R → ∀ u v, 0 < u → 0 < v →
    m R u = (u / v) ^ (d / (2 - d)) * m (R * (u / v) ^ (1 / (2 - d))) v

variable {d : ℝ} {g m : ℝ → ℝ → ℝ}

theorem Comparison.half (h : Comparison d g m) {R u v : ℝ}
    (hR : 0 < R) (hv : 0 < v) (hu : v/2 ≤ u) (huv : u ≤ v) :
    m R v / 2 ≤ m R u := by
  have hp : 0 < u := by linarith
  have ht : 0 < u/v := div_pos hp hv
  have hh : 1/2 ≤ u/v := (le_div_iff₀ hv).2 (by linarith)
  have hl : u/v ≤ 1 := (div_le_one hv).2 huv
  have hd : 0 < 2 - d := by linarith [h.dim1]
  have hr := Real.rpow_le_rpow_of_exponent_ge ht hl
    (show d/(2-d) ≤ 1 by apply (div_le_one hd).2; linarith [h.dim1])
  rw [Real.rpow_one] at hr
  have hr' := Real.rpow_le_rpow_of_exponent_ge ht hl
    (show 0 ≤ 1 / (2-d) from (one_div_pos.mpr hd).le)
  rw [Real.rpow_zero] at hr'
  rw [h.dilate R hR u v hp hv, div_eq_inv_mul]
  apply mul_le_mul _ (h.nested _ R (mul_pos hR (Real.rpow_pos_of_pos ht _))
    (mul_le_of_le_one_right hR.le hr') v hv) (h.means _ hR _ hv) (Real.rpow_nonneg ht.le _)
  rw [← one_div]
  exact hh.trans hr

theorem Comparison.charge_gap_le (h : Comparison d g m) {R v : ℝ}
    (hR : 0 < R) (hv : 0 < v) : m R v ≤ (4 / v) * g R v := by
  obtain ⟨u, hu, eq⟩ := exists_hasDerivAt_eq_slope (g R) (m R)
    (show v/2 < v by linarith)
    (fun x hx => (h.diff R hR x ((half_pos hv).trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => h.diff R hR x ((half_pos hv).trans hx.1))
  have he := h.half hR hv hu.1.le hu.2.le
  rw [eq] at he
  have hmul := (le_div_iff₀ (show 0 < v-v/2 by linarith)).1 he
  rw [div_mul_eq_mul_div, le_div_iff₀ hv]
  linarith [h.ordered R hR _ (half_pos hv)]

theorem Comparison.charge_gap (h : Comparison d g m) {v : ℝ} (hv : 0 < v)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ R, 1 ≤ R → c * Real.exp (-(ε * R^2)) ≤ Real.exp (-(g R v * R^2))) :
    Tendsto (fun R => m R v) atTop (𝓝 0) := by
  have ht := gap_tendsto (g := fun R => g R v)
    (fun R hR => h.ordered R (zero_lt_one.trans_le hR) v hv) hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun R => (4/v) * g R v) atTop (𝓝 0) by
      simpa using ht.const_mul (4/v)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using h.means _ hR _ hv
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using h.charge_gap_le hR hv

/-- Jensen in the single direction required for changing the boundary law. -/
theorem exp_integral_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (he : Integrable (fun x => Real.exp (f x)) μ)
    {a : ℝ} (ha : a ≤ ∫ x, f x ∂μ) :
    Real.exp a ≤ ∫ x, Real.exp (f x) ∂μ := by
  have hle : ∀ x, Real.exp a * ((f x - a) + 1) ≤ Real.exp (f x) := by
    intro x
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f x - a)) (Real.exp_pos a).le
    rwa [← Real.exp_add, add_sub_cancel] at h
  have hs : Integrable (fun x => f x - a) μ := hf.sub (integrable_const a)
  have hi : Integrable (fun x => f x - a + 1) μ := hs.add (integrable_const (1 : ℝ))
  have hm := integral_mono (hi.const_mul (Real.exp a)) he hle
  rw [integral_const_mul, integral_add hs (integrable_const (1 : ℝ)),
    integral_sub hf (integrable_const a)] at hm
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
  exact (le_mul_of_one_le_right (Real.exp_pos a).le (by linarith)).trans hm

/-- The Jensen estimate giving charge coincidence, with an arbitrary finite-volume
Dirichlet law and a scale-independent centered Gaussian harmonic correction.
The angle measure can be any probability charging neighborhoods of zero.
No boundary-strip, trace class, or Whitney hypothesis is used in this step. -/
theorem Comparison.small_ball_charge
    (h : Comparison d g m) {v : ℝ} (hv : 0 < v)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (μ : Measure X) [ProbabilityTheory.IsGaussian μ] (hc : (∫ x, x ∂μ) = 0)
    (θ : Measure ℝ) [IsProbabilityMeasure θ]
    (hθ : ∀ s : ℝ, 0 < s → 0 < θ.real (Metric.ball (0 : ℝ) s))
    {Ω : Type*} [MeasurableSpace Ω] (ν : ℝ → Measure Ω)
    [∀ R, IsProbabilityMeasure (ν R)]
    (Δ : ℝ → X × ℝ → Ω → ℝ)
    (hi : ∀ R, 1 ≤ R → ∀ z, Integrable (Δ R z) (ν R))
    (hie : ∀ R, 1 ≤ R → ∀ z, Integrable (fun ω => Real.exp (Δ R z ω)) (ν R))
    (hm : ∀ R, 1 ≤ R →
      Integrable (fun z => ∫ ω, Real.exp (Δ R z ω) ∂ν R) (μ.prod θ))
    (hl : ∀ R, 1 ≤ R →
      (∫ z, (∫ ω, Real.exp (Δ R z ω) ∂ν R) ∂μ.prod θ) =
        Real.exp (-(g R v * R^2)))
    {C : ℝ} (hC : 0 < C)
    (hb : ∀ R, 1 ≤ R → ∀ z : X × ℝ,
       -(C * (‖z.1‖^2 + |z.2|^2) * R^2) ≤ ∫ ω, Δ R z ω ∂ν R) :
    Tendsto (fun R => m R v) atTop (𝓝 0) := by
  refine h.charge_gap hv ?_
  intro ε hε
  let s := Real.sqrt (ε / (2*C))
  have hs : 0 < s := by unfold s; positivity
  let E := Metric.ball (0 : X) s ×ˢ Metric.ball (0 : ℝ) s
  refine ⟨(μ.prod θ).real E, ?_, ?_⟩
  · rw [measureReal_prod_prod]
    exact mul_pos (gaussian_small_ball μ hc hs) (hθ s hs)
  intro R hR
  rw [← hl R hR]
  refine event_integral (μ.prod θ) (hm R hR) (Eventually.of_forall fun z =>
    integral_nonneg (fun _ => (Real.exp_pos _).le)) (measurableSet_ball.prod measurableSet_ball) _ ?_
  intro z hz
  have hu := Metric.mem_ball.mp hz.1
  have hw := Metric.mem_ball.mp hz.2
  rw [dist_zero_right] at hu
  rw [dist_zero_right, Real.norm_eq_abs] at hw
  have hu2 := pow_le_pow_left₀ (norm_nonneg _) hu.le 2
  have hw2 := pow_le_pow_left₀ (abs_nonneg _) hw.le 2
  have hval : C * (s^2+s^2) = ε := by
    unfold s
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  apply exp_integral_lower (ν R) (hi R hR z) (hie R hR z)
  refine le_trans ?_ (hb R hR z)
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (add_le_add hu2 hw2) hC.le).trans hval.le) (sq_nonneg R))

end Pressure
end Debye

