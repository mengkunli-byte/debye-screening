import DBPotDispersion

/-! # A summable residual, uniformly in the vertical displacement -/
open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Debye.Pot

def rem (b t : ℝ) :=
  (if t ≤ π then exp (-b*speed t)/spread t else 0) - exp (-(1+b)*t)/t

def major (t : ℝ) := (if t ≤ π then (723:ℝ) else 0) + exp (-t)
variable {t b : ℝ}

lemma decay {x y : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    (exp (-b*x)-exp (-b*y))*x ≤ |x-y| := by
  have he : exp (-b*x) * (1 - b*(y-x)) ≤ exp (-b*y) := by
    have ht := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (b*(y-x))) (exp_pos (-b*x)).le
    rwa [← exp_add,show -b*x + -(b*(y-x)) = -b*y by ring] at ht
  have ht : exp (-b*x) * (b*x) ≤ 1 := by
    rw [neg_mul, exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (b*x)]
  calc
    _ ≤ exp (-b*x)*(b*x)*(y-x) := by nlinarith only [mul_le_mul_of_nonneg_right he hx]
    _ ≤ exp (-b*x)*(b*x)*|x-y| := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (neg_sub x y).symm.le.trans (neg_le_abs _)
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) ht

lemma damping (hb : 0 ≤ b) (ht : 0 < t) (ht' : t ≤ π) :
    |exp (-b*speed t)-exp (-b*t)| ≤ 720*t := by
  obtain ⟨ha,hj⟩ := speed_est ht ht'
  have hx := speed_pos ht ht'
  have he := (decay (y:=t) hb hx.le).trans hj
  have hv := (decay (y:=speed t) hb ht.le).trans ((abs_sub_comm _ _).le.trans hj)
  rw [abs_sub_le_iff]
  constructor
  · apply le_of_mul_le_mul_right _ hx
    nlinarith
  · apply le_of_mul_le_mul_right _ ht
    nlinarith

lemma base_error (ht : 0 < t) (ht' : t ≤ π) :
    |1/spread t - exp (-t)/t| ≤ 3 := by
  obtain ⟨ha,_,he⟩ := spread_est ht ht'
  have hp := spread_pos ht ht'
  have hu : |1/spread t - 1/t| ≤ 2 := by
    rw [div_sub_div _ _ hp.ne' ht.ne',abs_div,
      abs_of_pos (mul_pos hp ht),div_le_iff₀ (mul_pos hp ht),one_mul,mul_one,abs_sub_comm]
    nlinarith
  have hv : |1/t-exp (-t)/t| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht,abs_le]
    constructor <;> linarith [one_sub_le_exp_neg t,exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)]
  exact (abs_sub_le _ (1/t) _).trans (by linarith)

lemma rem_price (hb : 0 ≤ b) (ht : 0 < t) : |rem b t| ≤ major t := by
  unfold rem major
  by_cases h : t ≤ π
  · rw [ite_eq_left h,ite_eq_left h]
    have hd := damping hb ht h
    have hp : exp (-b*speed t) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (speed_pos ht h).le)
    have hr : exp (-t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
    have hu : exp (-(1+b)*t) = exp (-t)*exp (-b*t) := by rw [← exp_add]; congr 1; ring
    rw [hu,show exp (-b*speed t)/spread t - exp (-t)*exp (-b*t)/t =
      exp (-b*speed t)*(1/spread t-exp (-t)/t) +
        exp (-t)*((exp (-b*speed t)-exp (-b*t))/t) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),abs_div,abs_of_pos ht]
    linarith only [mul_le_mul hp (base_error ht h) (abs_nonneg _) zero_le_one,
      mul_le_mul hr ((div_le_iff₀ ht).mpr hd) (by positivity) zero_le_one,exp_pos (-t)]
  · rw [ite_eq_right h,ite_eq_right h,zero_sub,abs_neg,zero_add,abs_of_pos (by positivity)]
    exact (div_le_self (exp_pos _).le (by linarith [pi_gt_three])).trans
      (exp_le_exp.mpr (by nlinarith))

lemma major_int : IntegrableOn major (Ioi 0) := by
  have hi : IntegrableOn (fun _ : ℝ => (723:ℝ)) (Iic π)
      (volume.restrict (Ioi 0)) := by
    rw [IntegrableOn,Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioi_inter_Iic]
    exact integrable_const _
  exact (hi.integrable_indicator measurableSet_Iic).add (integrableOn_exp_neg_Ioi 0)

lemma rem_meas (b : ℝ) : Measurable (rem b) := by
  have ht := spread_cont.measurable
  have hr := root_cont.measurable
  unfold rem speed
  apply Measurable.sub
  · apply Measurable.ite (measurableSet_le measurable_id measurable_const)
    · exact ((measurable_const.mul hr.log).exp).div ht
    · exact measurable_const
  · fun_prop

lemma rem_abs (hb : 0 ≤ b) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖rem b t‖ ≤ major t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_eq_abs]
  exact rem_price hb ht

lemma rem_int (hb : 0 ≤ b) : IntegrableOn (rem b) (Ioi 0) :=
  major_int.mono' (rem_meas b).aestronglyMeasurable (rem_abs hb)

lemma rem_damp (ht : 0 < t) : Tendsto (fun b => rem b t) atTop (𝓝 0) := by
  have hh : Tendsto (fun b : ℝ => exp (-(1+b)*t)/t) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left _ (1:ℝ) tendsto_id)).atBot_mul_const ht)
    simpa [Function.comp_def] using he.div_const t
  have hi : Tendsto (fun b => if t ≤ π then exp (-b*speed t)/spread t else 0) atTop (𝓝 0) := by
    by_cases h : t ≤ π
    · simp only [ite_eq_left h]
      have he := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_mul_const (speed_pos ht h))
      simpa [Function.comp_def] using he.div_const (spread t)
    · simp [h]
  simpa [rem] using hi.sub hh

lemma rem_vanish : Tendsto (fun b => ∫ t in Ioi (0:ℝ), ‖rem b t‖) atTop (𝓝 0) := by
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi (0:ℝ))) (l:=atTop) (F:= fun b t => ‖rem b t‖)
    (f:=fun _ => (0:ℝ)) major
    (Eventually.of_forall fun b => (rem_meas b).norm.aestronglyMeasurable)
    (by filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb; simpa using rem_abs hb)
    major_int
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;
        simpa using (rem_damp ht).norm)
  simpa using hi

end Debye.Pot
