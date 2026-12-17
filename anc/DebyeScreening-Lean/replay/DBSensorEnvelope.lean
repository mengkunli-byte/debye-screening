import DBSensorJensen
import DBRatioProxy

/-! From fixed Fourier coefficients to the genuine interacting weight. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Sensor
variable {ι : Type} [Fintype ι]

variable (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]

def harmonic (a : ι → ℝ) (k : ℕ) :=
  ∫ z, Real.exp (signal a z.1 z.2) * Real.cos (k*z.2) ∂μ.prod Grid.angleLaw

lemma series (a : ι → ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => coeff μ a 0 k n / (n.factorial:ℝ)) (harmonic μ a k) := by
  let ν := μ.prod Grid.angleLaw
  let F (n : ℕ) (z : (ι → ℝ) × ℝ) := angle a 0 k n z / (n.factorial:ℝ)
  have hi (n) : Integrable (F n) ν := (angle_int μ a 0 k n).div_const _
  let L := ∑ i, |a i|
  have hn (n) (z) : ‖F n z‖ ≤ L^n / (n.factorial:ℝ) := by
    unfold F
    rw [norm_div,Real.norm_eq_abs (n.factorial:ℝ),
      abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (angle_le a 0 k n z) (by positivity)
  have hn' (n) : (∫ z, ‖F n z‖ ∂ν) ≤ L^n / (n.factorial:ℝ) := by
    have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.prod Grid.angleLaw))
    simpa using integral_mono (hi n).norm (integrable_const _) (hn n)
  have ht : Summable (fun n => ∫ z, ‖F n z‖ ∂ν) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) hn'
      (Real.summable_pow_div_factorial _)
  have hs : Summable (fun n => ∫ z,F n z ∂ν) :=
    ht.of_norm_bounded (fun _ => norm_integral_le_integral_norm _)
  have he (z : (ι → ℝ) × ℝ) :
      ∑' n, F n z = Real.exp (signal a z.1 z.2) * Real.cos (k*z.2) := by
    simp only [F,angle,LinearMap.zero_apply,zero_add,Int.cast_natCast,
      show ∀ a b c : ℝ, a*b/c=a/c*b from fun a b c => by ring,Real.exp_eq_exp_ℝ]
    exact ((NormedSpace.expSeries_div_hasSum_exp (signal a z.1 z.2)).mul_right (Real.cos (k*z.2))).tsum_eq
  have hi' := hs.hasSum
  rw [integral_tsum_of_summable_integral_norm hi ht] at hi'
  simp_rw [he] at hi'
  simpa only [ν,F,integral_div,coeff,harmonic] using hi'

variable {μ} {A : Order.CovOp ι} {a : ι → ℝ}

lemma bound_above (h : Order.Centred μ A) (ha : 0 ≤ a) (B : RealBox ι) (hb : B.Grounded)
    (hd : a ≤ B.activity) (hc : ∀ f : Observable ι, B.bare.dualVar f ≤ f (A f))
    (k : ℕ) :
    harmonic μ a k ≤ B.Z / B.bare.Z := by
  have hi := hasSum_le (fun n => div_le_div_of_nonneg_right
    (upper h ha B hb hd hc 0 k n) (by positivity : 0 ≤ (n.factorial:ℝ)))
    (series μ a k) (B.cos_series hb 0)
  simpa only [add_zero,RealBox.Z_ratio] using hi

lemma bound_below (h : Order.Centred μ A)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) (hp : 0 ≤ w)
    (M : ℝ) (hM : 0 ≤ M) (n : ℕ) :
    (M/2)^n * Real.exp (-((n:ℝ) * diag A w +
      (n:ℝ)*((n:ℝ)-1) * avg w (A (avg w)))/2) / (n.factorial:ℝ)
      ≤ harmonic μ (M • w) n := by
  have h0 : 0 ≤ M • w := fun i => mul_nonneg hM (hp i)
  apply le_trans (div_le_div_of_nonneg_right (target_terms h w hw hp M hM n) (by positivity))
  exact le_hasSum (series μ (M • w) n) n (fun j _ => div_nonneg
    (positive h h0 0 n j) (by positivity))

lemma quantitative {M g L D V : ℝ} (hl : 0 ≤ L)
    (hm : Real.exp (g-L) ≤ M/2) (hd : D ≤ 2*g+L) (hv : V ≤ L) (n : ℕ) :
    Real.exp (-((2*L+1)*(n:ℝ)^2)) ≤
      (M/2)^n * Real.exp (-((n:ℝ)*D+(n:ℝ)*((n:ℝ)-1)*V)/2) / (n.factorial:ℝ) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hh : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have hq : 0 ≤ (n:ℝ) * ((n:ℝ)-1) := by nlinarith
  have hfac : (n.factorial : ℝ) ≤ Real.exp ((n:ℝ)^2) := by
    have h₁ : (n.factorial : ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    have h₂ : (n:ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n:ℝ)]
    apply h₁.trans
    rw [sq,Real.exp_nat_mul]
    exact pow_le_pow_left₀ hn h₂ n
  rw [le_div_iff₀ (by positivity : 0 < (n.factorial : ℝ))]
  refine le_trans (mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le hm n) (Real.exp_pos _).le)
  rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left hd hn,mul_le_mul_of_nonneg_left hv hq,
    mul_le_mul_of_nonneg_left hh hl,mul_nonneg hl (sq_nonneg (n:ℝ))]

theorem gaussian_envelope (h : Order.Centred μ A)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) (hp : 0 ≤ w)
    {g L M : ℝ} (hl : 0 ≤ L) (hm : Real.exp (g-L) ≤ M/2)
    (hd : diag A w ≤ 2*g+L) (hv : avg w (A (avg w)) ≤ L) (n : ℕ) :
    Real.exp (-((2*L+1)*(n:ℝ)^2)) ≤ harmonic μ (M • w) n :=
  (quantitative hl hm hd hv n).trans (bound_below h w hw hp M
    (by linarith [(Real.exp_pos (g-L))]) n)

end Debye.Sensor

