import DBSensorDensity
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
noncomputable section
namespace Debye.Sensor
open Grid

private def ray (t : ℂ) (x : ℝ) := (inner ℝ (phase x) t : ℂ) * Complex.I

private lemma ray_norm (t : ℂ) (x : ℝ) : ‖ray t x‖ ≤ ‖t‖ := by
  rw [ray,norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
  simpa [phi_norm] using (norm_inner_le_norm (𝕜:=ℝ) (phase x) t)

private lemma ray_shift (t : ℂ) (k : ℤ) (x : ℝ) :
    ray t x * phase ((k:ℝ)*x) =
    (t * Complex.I/2)*phase (((k-1:ℤ):ℝ)*x) +
    (conj t * Complex.I/2)*phase (((k+1:ℤ):ℝ)*x) := by
  have he : (inner ℝ (phase x) t : ℂ) = (t*conj (phase x)+conj (t*conj (phase x)))/2 := by
    rw [Complex.add_conj]
    change ((t*conj (phase x)).re : ℂ) = _
    push_cast
    ring
  rw [ray,he,map_mul,starRingEnd_self_apply,← phi_neg]
  push_cast
  rw [show ((k:ℝ)-1)*x = -x+k*x by ring,show ((k:ℝ)+1)*x = x+k*x by ring,
     ←phi_mul,←phi_mul]
  ring

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

private lemma ray_int (t : ℂ) (n : ℕ) (k : ℤ) :
    Integrable (fun x => ray t x ^ n * phase (k*x)) μ := by
  refine (integrable_const (‖t‖^n)).mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by unfold ray phase; fun_prop)
  · filter_upwards with x
    rw [norm_mul,phi_norm,mul_one,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ray_norm t x) _

private lemma ray_rec (t : ℂ) (n : ℕ) (k : ℤ) :
    (∫ x, ray t x ^ (n+1) * phase (k*x) ∂μ) =
        (t*Complex.I/2)*(∫ x, ray t x ^ n * phase (((k-1:ℤ):ℝ)*x) ∂μ)
      + (conj t*Complex.I/2)*(∫ x, ray t x ^ n * phase (((k+1:ℤ):ℝ)*x) ∂μ) := by
  rw [←integral_const_mul,←integral_const_mul,←integral_add
      ((ray_int μ t n (k-1)).const_mul _) ((ray_int μ t n (k+1)).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  rw [pow_succ,mul_assoc,ray_shift]
  ring

private lemma ray_series (t : ℂ) :
    charFun (μ.map phase) t = ∑' n : ℕ, (∫ x, ray t x ^ n ∂μ) / (n.factorial:ℂ) := by
  let F (n : ℕ) (x : ℝ) := ray t x ^ n / (n.factorial:ℂ)
  have i (n : ℕ) : Integrable (F n) μ := by
    have hi := ray_int μ t n 0
    have hx : ∀ x, phase (((0:ℤ):ℝ)*x) = 1 := by simp [phase]
    simp_rw [hx,mul_one] at hi
    exact hi.div_const _
  have h (n : ℕ) : (∫ x, ‖F n x‖ ∂μ) ≤ μ.real Set.univ*(‖t‖^n/n.factorial) := by
    rw [← smul_eq_mul, ← integral_const]
    apply integral_mono (i n).norm (integrable_const _)
    intro x
    dsimp only [F]
    rw [norm_div,norm_pow,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (ray_norm t x) n) (by positivity)
  have hs : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) h
      ((Real.summable_pow_div_factorial ‖t‖).mul_left _)
  rw [charFun_apply,integral_map (by unfold phase; fun_prop) (by fun_prop)]
  change (∫ x, Complex.exp (ray t x) ∂μ) = _
  rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div,
    ← integral_tsum_of_summable_integral_norm i hs]
  apply tsum_congr
  intro n
  exact integral_div _ _

variable {μ} {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem phase_law
    (h : ∀ n : ℕ, (∫ x, phase (n*x) ∂μ) = ∫ x, phase (n*x) ∂ν) :
    μ.map phase = ν.map phase := by
  have a (k : ℤ) : (∫ x, phase ((k:ℝ)*x) ∂μ) = ∫ x, phase ((k:ℝ)*x) ∂ν := by
    cases k with
    | ofNat n => simpa using h n
    | negSucc n =>
      have hh := congrArg (conj) (h (n+1))
      simp only [← integral_conj, ← phi_neg] at hh
      rw [show ((Int.negSucc n:ℤ):ℝ) = -((↑(n+1:ℕ)):ℝ) by push_cast; ring]
      simpa only [neg_mul] using hh
  apply Measure.ext_of_charFun
  funext t
  rw [ray_series,ray_series]
  have b (n : ℕ) (k : ℤ) : (∫ x, ray t x ^ n * phase (k*x) ∂μ) =
        ∫ x, ray t x ^ n * phase (k*x) ∂ν := by
    induction n generalizing k with
    | zero => simpa using a k
    | succ n ih => rw [ray_rec,ray_rec,ih,ih]
  apply tsum_congr
  intro n
  have hh := b n 0
  simpa only [Int.cast_zero,zero_mul,phase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    mul_one] using congrArg (fun z : ℂ => z / (n.factorial:ℂ)) hh

end Debye.Sensor

