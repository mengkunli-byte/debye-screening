import DBMassBound
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace Debye.Mass
open RealBox Grid Cross
variable {n : ℕ} {d a t y : ℝ}

lemma cap_sheet [NeZero n] (d a : ℝ) (ht : 0 < t) (x : Heights n) :
    (box n d a 0 .N).weight x * exp (-t/2 * cap x) ≤
      (box n d a t .N).weight (principalX x) := by
  calc
    _ ≤ (box n d a 0 .N).weight x * exp (-t/2 * W (principalX x)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (cap_principal x) (by linarith))) ((box _ _ _ _ _).weight_pos x).le
    _ = (box n d a t .N).weight (principalX x) := by
      rw [center_lift,weight_step, W_center,V_step x,mean_step,pulse,
         mul_assoc ((box _ _ _ _ _).weight x),← exp_add]
      congr 2
      ring

lemma bounded_real {μ : Measure (Heights n)} [IsProbabilityMeasure μ]
    {f : Heights n → ℝ} (hf : Measurable f) (h01 : ∀ x,0 ≤ f x ∧ f x ≤ 1) :
    Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun x =>
    by rw [Real.norm_eq_abs,abs_of_nonneg (h01 x).1]; exact (h01 x).2)

lemma cap_step [NeZero n] : invariant (cap (n:=n)) := by
  intro x k
  rw [cap,cap,V_step x,mean_step,mul_comm (2*π) _,Real.cos_add_int_mul_two_pi]

lemma sheet_bound [NeZero n] (p : Site n) (hd : 0 < d) (ha : 0 ≤ a) (ht : 0 < t)
    (f : Heights n → ℝ) (hf : Measurable f) (h01 : ∀ x,0 ≤ f x ∧ f x ≤ 1) :
    (∫ x,exp (-t/2*cap x) * f (principalX x) ∂freeLaw p d a) ≤
      baseZ p d a t * (∫ x,f x ∂(box n d a t .N).law) := by
  let B := box n d a t .N
  let R := box n d a 0 .N
  have hg := grounded n d a t .N hd ht.le (Or.inr ht)
  have hp := B.prob hg
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have htn : 0 < t*(n:ℝ)^2 := by positivity
  let G := fun x => ∑' k : ℤ, B.weight (x+step k) * f (x+step k)
  have hi (x : Heights n) : Summable (fun k => B.weight (x + step k)) := by
    simp only [B,weight_step]
    exact (pulse_sum htn _).mul_left _
  have hj (x : Heights n) : Summable (fun k => B.weight (x + step k) * f (x+step k)) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (B.weight_pos _).le (h01 _).1)
      (fun k => mul_le_of_le_one_right (B.weight_pos _).le (h01 _).2) (hi x)
  have hu (x : Heights n) : G x ≤ (1+extra (t*n^2))*R.weight x := by
    calc
      _ ≤ ∑' k, B.weight (x+step k) := (hj x).tsum_le_tsum
        (fun k => mul_le_of_le_one_right (B.weight_pos _).le (h01 _).2) (hi x)
      _ = funding t x * R.weight x := by
        simp only [B,weight_step,tsum_mul_left,funding,theta,R]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((funding_le ht x).trans (theta_le htn _))
        (R.weight_pos x).le
  have hs := fold (p:=p) (B.law_weight_int hg (bounded_real hf h01))
    (fun v=> mul_nonneg (B.weight_pos v).le (h01 v).1) (G:=G) (fun v => (hj v).hasSum)
  have hm : Measurable G := by
    unfold G
    exact Measurable.tsum (fun k =>
      (B.weight_cont.measurable.comp (measurable_id.add_const (step k))).mul
        (hf.comp (measurable_id.add_const (step k))))
  have hG : Integrable G (volume.restrict (strip p)) :=
    ((strip_int p hd ha).const_mul _).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ G x from
          tsum_nonneg fun k=>mul_nonneg (B.weight_pos _).le (h01 _).1)]
        exact hu x)
  let F := fun x => exp (-t/2*cap x) * f (principalX x)
  have hF : Measurable F :=
    (cap_meas.const_mul _).exp.mul (hf.comp principalLift_meas)
  have hF' (x : Heights n) : ‖F x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F x from mul_nonneg (exp_pos _).le (h01 _).1)]
    exact (mul_le_of_le_one_right (exp_pos _).le (h01 _).2).trans (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (cap_nn x)))
  have hc : Integrable (fun x => R.weight x * F x) (volume.restrict (strip p)) := by
    simp_rw [mul_comm (R.weight _)]
    exact (strip_int p hd ha).bdd_mul hF.aestronglyMeasurable (ae_of_all _ hF')
  have hh : (∫ x in strip p,R.weight x * F x) ≤ ∫ x in strip p,G x := by
    apply integral_mono hc hG
    intro x
    dsimp only [F]
    rw [←mul_assoc]
    refine (mul_le_mul_of_nonneg_right (cap_sheet d a ht x) (h01 _).1).trans ?_
    rw [center_lift]
    exact (hj x).le_tsum _ (fun k _ => mul_nonneg (B.weight_pos _).le (h01 _).1)
  have hI : invariant F := by
    intro x k
    dsimp only [F]
    rw [cap_step x,periodic_principal]
  rw [show R = box n d a 0 .N from rfl,strip_big p hd ha F hF hI,hs] at hh
  rw [baseZ,RealBox.eval,div_mul_eq_mul_div,le_div_iff₀ (stripZ_pos p hd ha)]
  rw [mul_comm,mul_div_cancel₀ _ (B.Z_pos hg).ne']
  exact hh

end Debye.Mass
