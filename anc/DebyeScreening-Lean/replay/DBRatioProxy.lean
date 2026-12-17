import DBRatioFourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Gaussian domination for an activated finite real Gibbs field
No mesh or volume uniformity is needed for the coefficient expansion.
The final proxy, unlike that expansion, is uniform in the activity.
-/
open MeasureTheory Finset
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι)

lemma cos_series (h : B.Grounded) (θ : ι → ℝ) :
    HasSum (fun n : ℕ => B.coef θ 0 0 n / (n.factorial:ℝ))
      (∫ x,Real.exp (B.phaseSum (x+θ)) ∂B.bare.law) := by
  have := B.bare.prob h
  let F (n : ℕ) (x : ι → ℝ) := B.coeffTest θ 0 0 n x / (n.factorial:ℝ)
  have hi (n : ℕ) : Integrable (F n) B.bare.law :=
    (B.coeffTest_int θ 0 0 n h).div_const _
  have hn (n : ℕ) (x : ι → ℝ) : ‖F n x‖ ≤ B.budget^n / (n.factorial:ℝ) := by
    unfold F
    rw [norm_div,Real.norm_eq_abs (n.factorial:ℝ),abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (B.coeffTest_abs θ 0 0 n x) (by positivity)
  have hn' (n : ℕ) : (∫ x, ‖F n x‖ ∂B.bare.law) ≤ B.budget^n / (n.factorial:ℝ) := by
    simpa using integral_mono (hi n).norm (integrable_const _) (hn n)
  have ht : Summable (fun n => ∫ x, ‖F n x‖ ∂B.bare.law) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) hn'
      (Real.summable_pow_div_factorial _)
  have hs : Summable (fun n => ∫ x,F n x ∂B.bare.law) :=
    ht.of_norm_bounded (fun _ => norm_integral_le_integral_norm _)
  have he (x : ι → ℝ) : ∑' n, F n x = Real.exp (B.phaseSum (x+θ)) := by
    simp only [F,coeffTest,LinearMap.zero_apply,add_zero,Real.cos_zero,mul_one,Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
  have hi' := hs.hasSum
  rw [integral_tsum_of_summable_integral_norm hi ht] at hi'
  simp_rw [he] at hi'
  simpa only [F,integral_div,coef] using hi'

theorem cosine_max (h : B.Grounded) (ha : 0 ≤ B.activity) (θ : ι → ℝ) :
    (∫ x,Real.exp (B.phaseSum (x+θ)) ∂B.bare.law) ≤ B.Z / B.bare.Z := by
  have ht := hasSum_le (fun n => div_le_div_of_nonneg_right
    (B.coef_le θ 0 0 h ha n) (by positivity : 0 ≤ (n.factorial:ℝ)))
    (B.cos_series h θ) (B.cos_series h 0)
  simpa only [add_zero,Z_ratio] using ht

lemma exp_shift (h : B.Grounded) (l : Module.Dual ℝ (ι → ℝ)) (t : ℝ) (x : ι → ℝ) :
    B.weight x * Real.exp (t * l x) =
      Real.exp (B.dualVar l * t^2 / 2) * (B.bare.weight (x - t • B.solve l) *
        Real.exp (B.phaseSum ((x - t • B.solve l) + t • B.solve l))) := by
  rw [B.bare_weight,B.weight_exp,B.q_shift h,sub_add_cancel,←Real.exp_add,
    ←Real.exp_add,←Real.exp_add]
  congr 1
  ring

theorem activated_mgf (h : B.Grounded) (ha : 0 ≤ B.activity)
    (l : Module.Dual ℝ (ι → ℝ)) (t : ℝ) :
    Integrable (fun x => Real.exp (t*l x)) B.law ∧
    (∫ x,Real.exp (t*l x) ∂B.law) ≤ Real.exp (B.dualVar l * t^2 / 2) := by
  let g (x : ι → ℝ) := Real.exp (B.phaseSum (x + t • B.solve l))
  let f (x : ι → ℝ) := B.bare.weight x * g x
  have hc : Continuous f :=
    B.bare.weight_cont.mul (by unfold g phaseSum; fun_prop)
  have hi : Integrable f := by
    apply ((B.bare.weight_int h).mul_const (Real.exp B.budget)).mono'
      hc.aestronglyMeasurable
    filter_upwards with x
    unfold f g
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (B.bare.weight_pos _).le (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (B.phaseSum_le _))
      (B.bare.weight_pos _).le
  have hp : 0 < ∫ x,f x := by
    have hp (x : ι → ℝ) : 0 < f x := mul_pos (B.bare.weight_pos _) (Real.exp_pos _)
    apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi).mpr
    rw [show Function.support f = Set.univ from Set.eq_univ_of_forall (fun x => (hp x).ne')]
    exact Measure.measure_univ_pos.mpr (NeZero.ne volume)
  have ht : (∫ x,f x) ≤ B.Z := by
    have hc : (∫ x,g x ∂B.bare.law) ≤ B.Z / B.bare.Z := B.cosine_max h ha _
    rw [B.bare.eval] at hc
    exact (div_le_div_iff_of_pos_right (B.bare.Z_pos h)).mp hc
  have he : (∫ x,Real.exp (t*l x) ∂B.law) =
      Real.exp (B.dualVar l * t^2 / 2) * (∫ x,f x) / B.Z := by
    rw [B.eval]
    simp_rw [B.exp_shift h]
    rw [integral_const_mul,integral_sub_right_eq_self f]
  refine ⟨Integrable.of_integral_ne_zero (ne_of_gt ?_),?_⟩
  · rw [he]
    exact div_pos (mul_pos (Real.exp_pos _) hp) (B.Z_pos h)
  rw [he,div_le_iff₀ (B.Z_pos h)]
  exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le

end Debye.RealBox
