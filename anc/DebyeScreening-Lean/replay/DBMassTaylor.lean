import DBMassOrder
import DBRatioFourier

/-! A second-order estimate uniform under refinements of the lattice:
positivity of the coefficients replaces bounds on the sup norm. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace Debye.Mass
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B T η : ℝ} {f g : Ω → ℝ}

lemma pay_series (hf : Measurable f) (ha : ∀ x,‖f x‖ ≤ A)
    (hg : Measurable g) (hb : ∀ x,‖g x‖ ≤ B) (z : ℝ) :
    HasSum (fun n : ℕ => ((∫ x,f x*g x^n ∂μ)/(n.factorial:ℝ))*z^n)
      (∫ x,f x*exp (z*g x) ∂μ) := by
  let t (n : ℕ) (x : Ω) := f x * ((z*g x)^n/(n.factorial:ℝ))
  have ht (n : ℕ) : Measurable (t n) := by unfold t;fun_prop
  have hb' (n : ℕ) (x : Ω) : ‖t n x‖ ≤ A*((‖z‖*B)^n/(n.factorial:ℝ)) := by
    dsimp only [t]
    rw [norm_mul,norm_div,norm_pow,norm_mul,Real.norm_natCast]
    have hu := mul_le_mul_of_nonneg_left (hb x) (norm_nonneg z)
    exact mul_le_mul (ha x) (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hu n) (by positivity)) (by positivity)
      ((norm_nonneg _).trans (ha x))
  have hi (n : ℕ) : Integrable (t n) μ := (integrable_const _).mono'
    (ht n).aestronglyMeasurable (ae_of_all _ (hb' n))
  have hsum : Summable (fun n => ∫ x, ‖t n x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
      _ ((exp_real_sum (‖z‖*B)).mul_left A).summable
    intro n
    simpa using integral_mono (hi n).norm (integrable_const _) (hb' n)
  have hh : Summable (fun n => ∫ x,t n x ∂μ) :=
    Summable.of_norm_bounded hsum (fun i => norm_integral_le_integral_norm _)
  have he (x : Ω) : f x * exp (z*g x) = ∑' n, t n x :=
    ((exp_real_sum (z*g x)).mul_left (f x)).tsum_eq.symm
  simp_rw [he]
  rw [←integral_tsum_of_summable_integral_norm hi hsum]
  convert hh.hasSum using 1
  funext n
  simp only [t,mul_pow,←mul_div_assoc,integral_div,mul_left_comm (f _) (z^n),integral_const_mul]
  ring

lemma series_tail {c : ℕ → ℝ} {H : ℝ → ℝ} (hc : ∀ n,0 ≤ c n)
    (hs : ∀ u,HasSum (fun i => c i*u^i) (H u)) (ht : 0 < T) (he : 0 ≤ η) (he' : η ≤ T) :
    |H (-η) - (c 0 - η*c 1)| ≤ (η/T)^2 * H T := by
  have heq (u : ℝ) :
      c 0 + c 1 * u + (∑' i : ℕ, c (i+2) * u^(i+2)) = H u := by
    have h := ((hs u).summable.sum_add_tsum_nat_add 2).trans (hs u).tsum_eq
    simpa only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one] using h
  have hsu (u : ℝ) : Summable (fun i : ℕ => c (i+2)*u^(i+2)) :=
    (summable_nat_add_iff 2).mpr (hs u).summable
  have heq' : H (-η) - (c 0 - η*c 1) = ∑' i : ℕ,c (i+2)*(-η)^(i+2) := by
    linarith only [heq (-η)]
  rw [heq',← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm (hsu (-η)).norm).trans
  have htop := (hsu T).mul_left ((η/T)^2)
  have H1 (i : ℕ) : ‖c (i+2)*(-η)^(i+2)‖ ≤ (η/T)^2*(c (i+2)*T^(i+2)) := by
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_of_nonneg he,abs_of_nonneg (hc _),
      pow_add,pow_add]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ he he' i) (sq_nonneg _)) (hc (i+2))).trans
    apply le_of_eq;field_simp
  apply ((hsu (-η)).norm.tsum_le_tsum H1 htop).trans
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [heq T,hc 0,mul_nonneg (hc 1) ht.le]

lemma pay_tail (hf : Measurable f) (ha : ∀ x,‖f x‖ ≤ A)
    (hg : Measurable g) (hb : ∀ x,‖g x‖ ≤ B)
    (hc : ∀ n : ℕ,0 ≤ ∫ x,f x*g x^n ∂μ)
    (ht : 0 < T) (he : 0 ≤ η) (he' : η ≤ T) :
    |(∫ x,f x*exp (-η*g x) ∂μ) - ((∫ x,f x ∂μ) - η*∫ x,f x*g x ∂μ)| ≤
      (η/T)^2 * ∫ x,f x*exp (T*g x) ∂μ := by
  simpa using series_tail (fun i => div_nonneg (hc i) (Nat.cast_nonneg i.factorial))
    (pay_series hf ha hg hb) ht he he'

end Debye.Mass
