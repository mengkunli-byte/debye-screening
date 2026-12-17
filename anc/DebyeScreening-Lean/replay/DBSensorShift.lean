import DBSensorEnvelope
open MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
namespace Debye.Sensor
open Grid
variable {ι : Type} [Fintype ι]

lemma phi_mul (a b : ℝ) : phase a * phase b = phase (a+b) := by
  simp [phase,mul_add,Complex.exp_add]
lemma phi_neg (a : ℝ) : phase (-a) = conj (phase a) := by
  simp [phase,← Complex.exp_conj]
lemma phi_norm (a : ℝ) : ‖phase a‖ = 1 := by
  rw [phase,mul_comm,Complex.norm_exp_ofReal_mul_I]

lemma ang_neg {f : ℝ → ℂ} (h : Function.Periodic f (2*Real.pi)) :
    (∫ t, f (-t) ∂angleLaw) = ∫ t, f t ∂angleLaw := by
  rw [angleLaw, integral_smul_measure, integral_smul_measure]
  congr 1
  rw [←intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*Real.pi by positivity),
    ←intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*Real.pi by positivity),
    intervalIntegral.integral_comp_neg]
  simpa using h.intervalIntegral_add_eq (-(2*Real.pi)) 0

lemma ang_add {f : ℝ → ℂ} (h : Function.Periodic f (2*Real.pi)) (s : ℝ) :
    (∫ t, f (t+s) ∂angleLaw) = ∫ t, f t ∂angleLaw := by
  rw [angleLaw, integral_smul_measure, integral_smul_measure]
  congr 1
  rw [←intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*Real.pi by positivity),
    ←intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*Real.pi by positivity),
    intervalIntegral.integral_comp_add_right]
  simpa [add_comm (2*Real.pi)] using h.intervalIntegral_add_eq s 0

lemma central_neg {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ] {A : Order.CovOp ι}
    (h : Order.Centred μ A) : μ.map (fun x => -x) = μ := by
  apply Measure.ext_of_charFunDual
  funext f
  rw [charFunDual_apply,integral_map (by fun_prop) (by fun_prop),Order.cf h]
  have hg := h (-f.toLinearMap)
  simp only [map_neg,LinearMap.neg_apply,ContinuousLinearMap.coe_coe,neg_neg] at hg ⊢
  simpa only [phase,mul_comm] using hg

def weighted (a : ι → ℝ) (k : ℕ) (x : ι → ℝ) (t : ℝ) :=
   (Real.exp (signal a x t):ℂ) * phase (k*t)

lemma weighted_per (a : ι → ℝ) (k : ℕ) (x : ι → ℝ) :
    Function.Periodic (weighted a k x) (2*Real.pi) := by
  intro t
  rw [weighted,weighted,show signal a x (t+2*Real.pi) = signal a x t by
    simp [signal,←add_assoc],mul_add,←phi_mul]
  have ht : phase ((k:ℝ)*(2*Real.pi)) = 1 := by
    rw [phase]
    push_cast
    rw [show Complex.I * (↑k * (2 * ↑Real.pi)) = (k:ℂ)*(2 * ↑Real.pi * Complex.I) by ring]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  rw [ht,mul_one]

lemma weighted_bound (a x : ι → ℝ) (k : ℕ) (t : ℝ) :
    ‖weighted a k x t‖ ≤ Real.exp (∑ i, |a i|) := by
  rw [weighted,norm_mul,phi_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact (le_abs_self _).trans (amp _ _ _)

variable {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ] {A : Order.CovOp ι}

lemma weighted_int (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (a : ι → ℝ) (k : ℕ) :
    Integrable (fun z => weighted a k z.1 z.2) (μ.prod angleLaw) := by
  refine (integrable_const (Real.exp (∑ i, |a i|))).mono'
     (Continuous.aestronglyMeasurable (by unfold weighted signal phase; fun_prop)) ?_
  filter_upwards with z
  exact weighted_bound _ _ _ _

lemma harmonic_real (h : Order.Centred μ A) (a : ι → ℝ) (k : ℕ) :
    (∫ x, ∫ t, weighted a k x t ∂angleLaw ∂μ) = (harmonic μ a k : ℂ) := by
  let Z := ∫ x, ∫ t, weighted a k x t ∂angleLaw ∂μ
  have hz : conj Z = Z := by
    have hi := (weighted_int μ a k).integral_prod_left
    have ha : AEStronglyMeasurable (fun x => ∫ t, weighted a k x t ∂angleLaw)
        (μ.map (fun x => -x)) := by rw [central_neg h]; exact hi.aestronglyMeasurable
    have hm := integral_map (measurable_neg (G:=ι → ℝ)).aemeasurable ha
    rw [central_neg h] at hm
    apply Eq.trans _ hm.symm
    unfold Z
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    rw [← integral_conj, ←ang_neg (weighted_per a k (-x))]
    apply integral_congr_ae
    filter_upwards with t
    have he : signal a (-x) (-t) = signal a x t := by simp only [signal,Pi.neg_apply,←neg_add,Real.cos_neg]
    rw [weighted,weighted,he,mul_neg,phi_neg,map_mul,Complex.conj_ofReal]
  have hr : Z.re = harmonic μ a k := by
    unfold Z
    rw [← integral_prod _ (weighted_int μ a k)]
    have hh := integral_re (weighted_int μ a k)
    change (∫ z, (weighted a k z.1 z.2).re ∂μ.prod angleLaw) =
      (∫ z, weighted a k z.1 z.2 ∂μ.prod angleLaw).re at hh
    rw [←hh,harmonic]
    exact integral_congr_ae (ae_of_all _ fun z => by
      change (weighted a k z.1 z.2).re = Real.exp (signal a z.1 z.2) * Real.cos (k*z.2)
      rw [weighted,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        phase,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re])
  exact (Complex.conj_eq_iff_re.mp hz).symm.trans (congrArg Complex.ofReal hr)

/-- Character of a random phase shift after integrating the microscopic
Gaussian variables. A further independent phase will cancel the prefactor. -/
lemma shifted (h : Order.Centred μ A) (a : ι → ℝ) (k : ℕ) (s : ℝ) :
    (∫ x, ∫ t, (Real.exp (signal a x (s+t)) : ℂ) * phase (-(k:ℝ)*t)
        ∂angleLaw ∂μ) = (harmonic μ a k : ℂ) * phase (k*s) := by
  have he (x : ι → ℝ) :
      (∫ t, (Real.exp (signal a x (s+t)) : ℂ) * phase (-(k:ℝ)*t)
        ∂angleLaw) = conj (∫ t, weighted a k x t ∂angleLaw) * phase (k*s) := by
    rw [←ang_add (weighted_per a k x) s, ←integral_conj, ←integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    rw [weighted,map_mul,Complex.conj_ofReal,←phi_neg,mul_assoc,phi_mul,add_comm t s]
    rw [show -((k:ℝ)*(s+t)) + k*s = -(k:ℝ)*t by ring]
  simp_rw [he]
  rw [integral_mul_const,integral_conj,harmonic_real h,Complex.conj_ofReal]

end Debye.Sensor

