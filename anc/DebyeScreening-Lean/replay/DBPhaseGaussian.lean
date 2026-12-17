import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory

/-! # A discrete phase-difference estimator
The single- and two-increment identities are derived from a genuine Gaussian
measure; no independence of the two Gaussian increments is required.
The increments in this file are measured in radians. -/
noncomputable section
namespace Debye.Recovery
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
    {X Y : StrongDual ℝ E}

theorem centred_cos (h : (∫ a, X a ∂μ) = 0) :
    (∫ a, Real.cos (X a) ∂μ) = Real.exp (-Var[⇑X; μ] / 2) := by
  have he := IsGaussian.charFunDual_eq (μ := μ) X
  rw [charFunDual_apply, integral_complex_ofReal, h] at he
  have hi : Integrable (fun a => Complex.exp (X a * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    exact Eventually.of_forall fun a => (Complex.norm_exp_ofReal_mul_I (X a)).le
  have hr := integral_re hi
  change (∫ a, (Complex.exp (X a * Complex.I)).re ∂μ) =
    (∫ a, Complex.exp (X a * Complex.I) ∂μ).re at hr
  simp only [Complex.exp_ofReal_mul_I_re, he, Complex.ofReal_zero, zero_mul, zero_sub] at hr
  rw [hr, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.ofReal_re, neg_div]

theorem centred_cos_sum (hx : (∫ a, X a ∂μ) = 0) (hy : (∫ a, Y a ∂μ) = 0)
    (t : ℝ) :
    (∫ a, Real.cos (X a + t * Y a) ∂μ) =
      Real.exp (-(Var[⇑X; μ] + 2 * t * cov[⇑X, ⇑Y; μ] + t^2* Var[⇑Y; μ])/2) := by
  have hxy : (∫ a, (X + t • Y) a ∂μ) = 0 := by
    change (∫ a, X a + t * Y a ∂μ) = 0
    rw [integral_add (IsGaussian.integrable_dual μ X)
      ((IsGaussian.integrable_dual μ Y).const_mul t), integral_const_mul, hx, hy]; ring
  have hv : Var[⇑(X+t • Y); μ] =
      Var[⇑X; μ] + 2 * t * cov[⇑X, ⇑Y; μ] + t^2* Var[⇑Y; μ] := by
    change Var[⇑X + t • ⇑Y; μ] = _
    rw [variance_add (IsGaussian.memLp_dual μ X 2 (by simp))
        ((IsGaussian.memLp_dual μ Y 2 (by simp)).const_smul t),
      covariance_smul_right, variance_smul, ← mul_assoc]
  exact (centred_cos hxy).trans (by rw [hv])


def estimate (μ : Measure E) (X : StrongDual ℝ E) (a : E) : ℝ :=
  Real.exp (Var[⇑X; μ] / 2) * Real.sin (X a)

def residual (μ : Measure E) (X : StrongDual ℝ E) (a : E) : ℝ :=
  estimate μ X a - X a

lemma estimate_memLp (μ : Measure E) [IsGaussian μ] (X : StrongDual ℝ E) :
    MemLp (estimate μ X) 2 μ := by
  have hs : MemLp (fun a => Real.sin (X a)) 2 μ :=
    memLp_of_bounded (a := -1) (b := 1)
      (Eventually.of_forall fun a => abs_le.mp (Real.abs_sin_le_one _)) (by fun_prop) _
  exact hs.const_smul (Real.exp (Var[⇑X; μ] / 2))

lemma residual_memLp (μ : Measure E) [IsGaussian μ] (X : StrongDual ℝ E) :
    MemLp (residual μ X) 2 μ :=
  (estimate_memLp μ X).sub (IsGaussian.memLp_dual μ X 2 (by simp))

private lemma cos_int (μ : Measure E) [IsGaussian μ] (X Y : StrongDual ℝ E) (t : ℝ) :
    Integrable (fun a => Real.cos (X a + t * Y a)) μ := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
  exact Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _

theorem estimate_mixed (hx : (∫ a, X a ∂μ) = 0) (hy : (∫ a, Y a ∂μ) = 0) :
    (∫ a, estimate μ X a * Y a ∂μ) = cov[⇑X, ⇑Y; μ] := by
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (s:=Set.univ) (x₀ := (0:ℝ)) (F:=fun t a=>Real.cos (X a+t*Y a))
    (F':=fun t a=> -Real.sin (X a+t*Y a) * Y a) (bound:=fun a=>|Y a|)
    Filter.univ_mem (Eventually.of_forall fun t => by fun_prop)
    (cos_int μ X Y 0) (by fun_prop)
    (Eventually.of_forall fun a t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
    (IsGaussian.integrable_dual μ Y).abs
    (Eventually.of_forall fun a t _ => by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (Y a)).const_add (X a)).cos)).2
  simp_rw [centred_cos_sum hx hy] at hd
  have hq := ((((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (cov[⇑X,⇑Y;μ])).const_add
    (Var[⇑X;μ])).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (Var[⇑Y;μ]))).neg.div_const 2).exp
  have hh := hd.unique hq
  simp only [zero_mul, mul_zero, add_zero, Pi.neg_apply, Pi.add_apply, Pi.pow_apply,
    Nat.reduceSub, pow_one, zero_pow (by decide : 2 ≠ 0), mul_one, neg_mul, integral_neg] at hh
  unfold estimate
  simp_rw [mul_assoc, integral_const_mul]
  have he : Real.exp (Var[⇑X; μ]/2) * Real.exp (-Var[⇑X; μ]/2) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
  linear_combination - Real.exp (Var[⇑X; μ]/2) * hh + cov[⇑X,⇑Y;μ] * he

theorem estimate_cross (hx : (∫ a, X a ∂μ) = 0) (hy : (∫ a, Y a ∂μ) = 0) :
    (∫ a, estimate μ X a * estimate μ Y a ∂μ) = Real.sinh (cov[⇑X, ⇑Y; μ]) := by
  have hform (a : E) :
      estimate μ X a * estimate μ Y a =
        (1/2 * Real.exp (Var[⇑X; μ]/2 + Var[⇑Y; μ]/2)) *
        (Real.cos (X a + -1 * Y a) - Real.cos (X a + 1 * Y a)) := by
    rw [neg_one_mul, one_mul, ← sub_eq_add_neg, Real.cos_sub, Real.cos_add, Real.exp_add]
    unfold estimate
    ring
  simp_rw [hform]
  rw [integral_const_mul, integral_sub (cos_int μ X Y (-1)) (cos_int μ X Y 1),
    centred_cos_sum hx hy, centred_cos_sum hx hy, Real.sinh_eq, mul_assoc, mul_sub,
    ← Real.exp_add, ← Real.exp_add]
  ring_nf

theorem residual_cross (hx : (∫ a, X a ∂μ) = 0) (hy : (∫ a, Y a ∂μ) = 0) :
    (∫ a, residual μ X a * residual μ Y a ∂μ) =
      Real.sinh (cov[⇑X, ⇑Y; μ]) - cov[⇑X, ⇑Y; μ] := by
  have hX := IsGaussian.memLp_dual μ X 2 (by simp)
  have hY := IsGaussian.memLp_dual μ Y 2 (by simp)
  have hA := estimate_memLp μ X
  have hB := estimate_memLp μ Y
  have hC := covariance_eq_sub hX hY
  rw [hx, zero_mul, sub_zero] at hC
  change cov[⇑X, ⇑Y;μ] = ∫ a, X a * Y a ∂μ at hC
  have he (a : E) :
      residual μ X a * residual μ Y a =
       (estimate μ X a * estimate μ Y a - estimate μ Y a * X a) -
        (estimate μ X a * Y a - X a * Y a) := by
    unfold residual; ring
  simp_rw [he]
  erw [integral_sub ((hA.integrable_mul hB).sub (hB.integrable_mul hX))
      ((hA.integrable_mul hY).sub (hX.integrable_mul hY)),
    integral_sub (hA.integrable_mul hB) (hB.integrable_mul hX),
    integral_sub (hA.integrable_mul hY) (hX.integrable_mul hY),
    estimate_mixed hx hy, estimate_mixed hy hx, ← hC, covariance_comm ⇑Y ⇑X,
    estimate_cross hx hy]
  ring

end Debye.Recovery
