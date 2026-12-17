import DBFreePatch
import DBRatioFourier
/-! Positive harmonics of a local periodic sensor, including arbitrary
singular Gaussian residuals. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Sensor
variable {ι : Type} [Fintype ι]
abbrev Observable (ι : Type) := Module.Dual ℝ (ι → ℝ)
def signal (a x : ι → ℝ) (t : ℝ) := ∑ i, a i * Real.cos (x i+t)
lemma amp (a x : ι → ℝ) (t : ℝ) : |signal a x t| ≤ ∑ i, |a i| :=
  (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

def angle (a : ι → ℝ) (f : Observable ι) (k : ℤ) (n : ℕ) (z : (ι → ℝ) × ℝ) :=
  signal a z.1 z.2 ^ n * Real.cos (f z.1 + k*z.2)

variable (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
def coeff (a : ι → ℝ) (f : Observable ι) (k : ℤ) (n : ℕ) :=
  ∫ z, angle a f k n z ∂μ.prod Grid.angleLaw

lemma angle_le (a : ι → ℝ) (f : Observable ι) (k : ℤ) (n : ℕ)
    (z : (ι → ℝ) × ℝ) : ‖angle a f k n z‖ ≤ (∑ i, |a i|)^n := by
  rw [angle,Real.norm_eq_abs,abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
    (pow_le_pow_left₀ (abs_nonneg _) (amp _ _ _) n)
lemma angle_int (a : ι → ℝ) (f : Observable ι) (k : ℤ) (n : ℕ) :
    Integrable (angle a f k n) (μ.prod Grid.angleLaw) := by
  have := f.continuous_of_finiteDimensional
  exact (integrable_const ((∑ i, |a i|)^n)).mono'
    (show Continuous (angle a f k n) by unfold angle signal; fun_prop).aestronglyMeasurable
    (ae_of_all _ (angle_le a f k n))

lemma start {A : Order.CovOp ι} (h : Order.Centred μ A)
    (a : ι → ℝ) (f : Observable ι) (k : ℤ) :
    coeff μ a f k 0 = if k = 0 then Real.exp (-(f (A f))/2) else 0 := by
  have hc := f.continuous_of_finiteDimensional
  have hi : Integrable (fun z : (ι → ℝ) × ℝ => phase (f z.1 + k*z.2))
      (μ.prod Grid.angleLaw) := by
    apply (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable
      (by unfold phase; fun_prop))
    filter_upwards with z
    rw [phase,mul_comm]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hs := integral_re hi
  have he (z : (ι → ℝ) × ℝ) :
      phase (f z.1 + k*z.2) = phase (f z.1) * phase (z.2 * k) := by
    simp only [phase,mul_comm z.2, Complex.ofReal_add,mul_add,Complex.exp_add]
  have hr (y : ℝ) : (phase y).re = Real.cos y := by
    rw [phase,mul_comm,Complex.exp_ofReal_mul_I_re]
  unfold coeff
  simp only [angle,pow_zero,one_mul,←hr]
  change (∫ z, (phase (f z.1 + k*z.2)).re ∂μ.prod Grid.angleLaw) =
    (∫ z, phase (f z.1 + k*z.2) ∂μ.prod Grid.angleLaw).re at hs
  rw [hs]
  simp_rw [he]
  rw [integral_prod_mul (μ:=μ) (ν:=Grid.angleLaw) (fun x => phase (f x))
    (fun t => phase (t*k)),Grid.integral_angle,h f]
  by_cases h0 : k=0
  · simp only [h0, Int.cast_zero,Grid.angleChar_zero, mul_one, Complex.ofReal_re, ite_true]
  · simp [Grid.angleChar_nonzero h0,h0]

lemma next (a : ι → ℝ) (f : Observable ι) (k : ℤ) (n : ℕ) :
    coeff μ a f k (n+1) =
    ∑ i, (a i/2) * (coeff μ a (f-LinearMap.proj i) (k-1) n +
                     coeff μ a (f+LinearMap.proj i) (k+1) n) := by
  let F (i : ι) := angle a (f - LinearMap.proj i) (k-1) n
  let G (i : ι) := angle a (f + LinearMap.proj i) (k+1) n
  have hi (i) : Integrable (F i) (μ.prod Grid.angleLaw) := angle_int μ _ _ _ _
  have hj (i) : Integrable (G i) (μ.prod Grid.angleLaw) := angle_int μ _ _ _ _
  have he (z : (ι → ℝ) × ℝ) : angle a f k (n+1) z =
      ∑ i, (a i/2) * (F i z + G i z) := by
    rw [angle,pow_succ]
    conv_lhs => arg 1; arg 2; rw [signal]
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [F,G,angle,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.proj_apply,
      Int.cast_sub,Int.cast_add,Int.cast_one]
    rw [show f z.1-z.1 i+(k-1:ℝ)*z.2=(f z.1+k*z.2)-(z.1 i+z.2) by ring,
        show f z.1+z.1 i+(k+1:ℝ)*z.2=(f z.1+k*z.2)+(z.1 i+z.2) by ring,
        ←mul_add (signal a z.1 z.2 ^ n),←Real.two_mul_cos_mul_cos]
    ring
  unfold coeff
  simp_rw [he]
  have hh (i : ι) (_ : i ∈ univ) :
      Integrable (fun z => a i/2 * (F i z + G i z)) (μ.prod Grid.angleLaw) :=
    ((hi i).add (hj i)).const_mul _
  rw [integral_finsetSum _ hh]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul, integral_add (hi i) (hj i)]

variable {μ} {A : Order.CovOp ι} {a : ι → ℝ}
lemma positive (h : Order.Centred μ A) (ha : 0 ≤ a) (f : Observable ι) (k : ℤ) (n : ℕ) :
    0 ≤ coeff μ a f k n := by
  induction n generalizing f k with
  | zero => rw [start _ h]; split <;> positivity
  | succ n ih =>
    rw [next]
    exact sum_nonneg fun i _ => mul_nonneg (div_nonneg (ha i) zero_le_two)
      (add_nonneg (ih _ _) (ih _ _))

lemma upper (h : Order.Centred μ A) (ha : 0 ≤ a) (B : RealBox ι) (hb : B.Grounded)
    (hd : a ≤ B.activity) (hc : ∀ f : Observable ι, B.bare.dualVar f ≤ f (A f))
    (f : Observable ι) (k : ℤ) (n : ℕ) :
    coeff μ a f k n ≤ B.coef 0 f 0 n := by
  induction n generalizing f k with
  | zero =>
    rw [start _ h, B.coef_zero _ _ _ hb,Real.cos_zero,mul_one]
    split
    · exact Real.exp_le_exp.mpr (by linarith [hc f])
    · positivity
  | succ n ih =>
    rw [next,B.coef_succ _ _ _ hb]
    simp only [Pi.zero_apply,sub_zero,add_zero]
    refine sum_le_sum fun i _ => mul_le_mul (div_le_div_of_nonneg_right (hd i) zero_le_two)
      (add_le_add (ih _ _) (ih _ _)) ?_ (div_nonneg ((ha i).trans (hd i)) zero_le_two)
    exact add_nonneg (positive h ha _ _ _) (positive h ha _ _ _)

end Debye.Sensor

