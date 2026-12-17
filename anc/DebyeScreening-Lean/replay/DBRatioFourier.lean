import DBGridTilt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Positive Fourier coefficients for arbitrary real phases
We work at finite mesh.  The normalized Gaussian characteristic
function is obtained from the genuine grounded energy in DBGibbsGreen.
The proof only expands as far as finite powers here. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι)
    (θ : ι → ℝ) (l : Module.Dual ℝ (ι → ℝ)) (a : ℝ)

def coeffTest (n : ℕ) (x : ι → ℝ) :=
  B.phaseSum (x+θ) ^ n * Real.cos (l x + a)

def coef (n : ℕ) := ∫ x,B.coeffTest θ l a n x ∂B.bare.law

lemma phase_abs (x : ι → ℝ) : |B.phaseSum x| ≤ B.budget := by
  unfold phaseSum budget
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma coeffTest_abs (n : ℕ) (x : ι → ℝ) :
    ‖B.coeffTest θ l a n x‖ ≤ B.budget ^ n := by
  rw [coeffTest,Real.norm_eq_abs,abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    (pow_le_pow_left₀ (abs_nonneg _) (B.phase_abs _) n)

lemma coeffTest_int (n : ℕ) (h : B.Grounded) :
    Integrable (B.coeffTest θ l a n) B.bare.law := by
  have := B.bare.prob h
  have hc : Continuous l := l.continuous_of_finiteDimensional
  apply (integrable_const _).mono' _ (ae_of_all _ (B.coeffTest_abs θ l a n))
  unfold coeffTest phaseSum
  exact Continuous.aestronglyMeasurable (by fun_prop)

lemma coef_zero (h : B.Grounded) :
    B.coef θ l a 0 = Real.exp (-B.bare.dualVar l/2) * Real.cos a := by
  have := B.bare.prob h
  have hc : Continuous l := l.continuous_of_finiteDimensional
  have hi : Integrable (fun x => phase (l x + a)) B.bare.law := by
    apply (integrable_const (1:ℝ)).mono' _ (ae_of_all _ (fun x => ?_))
    · exact Continuous.aestronglyMeasurable (by unfold phase; fun_prop)
    · unfold phase
      rw [mul_comm]
      exact (Complex.norm_exp_ofReal_mul_I _).le
  have hv (y : ℝ) : (phase y).re = Real.cos y := by
    rw [phase,mul_comm,Complex.exp_ofReal_mul_I_re]
  have he (y : ℝ) : phase (y+a) = phase y * phase a := by
    simp only [phase,Complex.ofReal_add,mul_add,Complex.exp_add]
  unfold coef
  simp only [coeffTest,pow_zero,one_mul]
  have hr := integral_re hi
  change (∫ x,(phase (l x+a)).re ∂B.bare.law) =
    (∫ x,phase (l x+a) ∂B.bare.law).re at hr
  simp only [hv] at hr
  rw [hr]
  simp_rw [he]
  rw [integral_mul_const, B.bare.gaussian_characteristic h (fun _ => rfl) l]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hv]

lemma coef_succ (h : B.Grounded) (n : ℕ) :
    B.coef θ l a (n+1) =
    ∑ i, (B.activity i / 2) * (B.coef θ (l-LinearMap.proj i) (a-θ i) n +
      B.coef θ (l+LinearMap.proj i) (a+θ i) n) := by
  let F (i : ι) := B.coeffTest θ (l-LinearMap.proj i) (a-θ i) n
  let G (i : ι) := B.coeffTest θ (l+LinearMap.proj i) (a+θ i) n
  have hi (i : ι) : Integrable (F i) B.bare.law := B.coeffTest_int _ _ _ n h
  have hj (i : ι) : Integrable (G i) B.bare.law := B.coeffTest_int _ _ _ n h
  have he (x : ι → ℝ) : B.coeffTest θ l a (n+1) x =
      ∑ i,(B.activity i/2) * (F i x + G i x) := by
    rw [coeffTest,pow_succ]
    conv_lhs => arg 1; arg 2; rw [phaseSum]
    rw [mul_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    simp only [F,G,coeffTest,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.proj_apply,
      Pi.add_apply]
    rw [show l x - x i + (a - θ i) = (l x+a)-(x i+θ i) by ring,
      show l x + x i + (a + θ i) = (l x+a)+(x i+θ i) by ring,
      ←mul_add (B.phaseSum (x+θ)^n), ←Real.two_mul_cos_mul_cos]
    ring
  unfold coef
  simp_rw [he]
  have hh (i : ι) (_ : i ∈ univ) : Integrable (fun x => B.activity i / 2 * (F i x + G i x)) B.bare.law :=
    ((hi i).add (hj i)).const_mul (B.activity i/2)
  rw [integral_finsetSum _ hh]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul, integral_add (hi i) (hj i)]

lemma coef_le (h : B.Grounded) (hA : 0 ≤ B.activity) (n : ℕ) :
    B.coef θ l a n ≤ B.coef 0 l 0 n := by
  induction n generalizing l a with
  | zero =>
    rw [B.coef_zero _ _ _ h,B.coef_zero _ _ _ h]
    exact mul_le_mul_of_nonneg_left (by rw [Real.cos_zero]; exact Real.cos_le_one _)
      (Real.exp_pos _).le
  | succ n ih =>
    rw [B.coef_succ _ _ _ h,B.coef_succ _ _ _ h]
    simp only [Pi.zero_apply,sub_zero,add_zero]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (add_le_add (ih _ _) (ih _ _)) (div_nonneg (hA i) zero_le_two)

end Debye.RealBox
