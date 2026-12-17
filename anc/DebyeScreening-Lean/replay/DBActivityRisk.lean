import DBRatioCompare
import DBRatioNewman
import DBGridTilt
/-! Joint attenuation and misalignment inequality.  The activity on the
weaker side can be dropped independently at each input; centers and
phase shifts on this side are arbitrary and can be dependent. -/

open Finset MeasureTheory
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι) (a θ : ι → ℝ)

def attenuation (x : ι → ℝ) :=
   Real.exp ((∑ i, a i * Real.cos (x i + θ i)) - B.q x / 2)

lemma attenuation_cont : Continuous (B.attenuation a θ) := by
  have := B.q_cont
  unfold attenuation
  fun_prop

lemma attenuation_psd (ha : 0 ≤ a) (ha' : a ≤ B.activity) (c : ι → ℝ) :
    KernelPSD (fun u v => B.attenuation a θ (c+u+v) * B.weight (u-v)) := by
  let P (u : ι → ℝ) := (2:ℝ)⁻¹ • c + u
  let q (u : ι → ℝ) (i : ι) := P u i + θ i / 2
  have e (i : ι) (u v : ι → ℝ) :
      a i * Real.cos ((c+u+v) i + θ i) + B.activity i * Real.cos ((u-v) i) =
       (B.activity i + a i)*Real.cos (q u i)*Real.cos (q v i) +
       (B.activity i - a i)*Real.sin (q u i)*Real.sin (q v i) := by
    have e1 : (c+u+v) i + θ i = q u i + q v i := by simp [q,P]; ring
    have e2 : (u-v) i = q u i - q v i := by simp [q,P]
    rw [e1,e2,Real.cos_add,Real.cos_sub]; ring
  have hk (s : Finset ι) : KernelPSD (fun u v =>
      Real.exp (-B.q (P u)) * Real.exp (-B.q (P v)) *
      Real.exp (∑ i ∈ s, (a i * Real.cos ((c+u+v) i + θ i) +
                           B.activity i * Real.cos ((u-v) i)))) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (KernelPSD.one (Ω:=ι → ℝ)).diag (fun u => Real.exp (-B.q (P u)))
    | @insert i s hi ih =>
      have hh := (ih.mul_exp (add_nonneg ((ha i).trans (ha' i)) (ha i))
        (fun u => Real.cos (q u i))).mul_exp (sub_nonneg.mpr (ha' i))
          (fun u => Real.sin (q u i))
      convert hh using 1
      funext u v
      rw [sum_insert hi, e, add_comm (_+_), Real.exp_add, Real.exp_add]
      simp only [mul_assoc]
  convert hk univ using 1
  funext u v
  have h1 : P u + P v = c+u+v := by ext; simp [P]; ring
  have h2 : P u - P v = u-v := by simp [P]
  have hs := B.par (P u) (P v)
  rw [h1,h2] at hs
  simp only [attenuation,weight,phaseSum,← Real.exp_add,sum_add_distrib]
  congr 1
  linarith only [hs]

lemma atten_upper (x : ι → ℝ) : B.attenuation a θ x ≤
    Real.exp (∑ i, |a i|) * B.bare.weight x := by
  rw [attenuation,B.bare_weight,← Real.exp_add,Real.exp_le_exp]
  have h : (∑ i, a i * Real.cos (x i + θ i)) ≤ ∑ i, |a i| := by
    refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  linarith only [h]

lemma atten_int (h : B.Grounded) :
    Integrable (B.attenuation a θ) volume := by
  refine ((B.bare.weight_int h).const_mul (Real.exp (∑ i, |a i|))).mono'
    (B.attenuation_cont a θ).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < B.attenuation a θ x from Real.exp_pos _)]
  exact B.atten_upper a θ x

lemma raw_square (h : B.Grounded) (u : ι → ℝ) (m : ℝ) :
    Integrable (fun x => B.weight x * (fieldSum u x - m)^2) volume := by
  have := B.prob h
  have hp : 0 ≤ fun x => B.weight x / B.Z :=
    fun x => div_nonneg (B.weight_pos x).le (B.Z_pos h).le
  have hi := ((fieldSum_mem u (B.coord_L2 h)).sub (memLp_const m)).integrable_sq
  have ht := (densityLaw_int hp (B.weight_cont.aemeasurable.div_const B.Z) _).mp hi
  have hh := ht.const_mul B.Z
  simpa only [Pi.sub_apply, ← mul_assoc,
    mul_div_cancel₀ _ (B.Z_pos h).ne'] using hh

lemma atten_square (h : B.Grounded) (u : ι → ℝ) (m : ℝ) :
    Integrable (fun x => B.attenuation a θ x * (fieldSum u x - m)^2) volume := by
  refine ((B.bare.raw_square h u m).const_mul (Real.exp (∑ i, |a i|))).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    exact (B.attenuation_cont a θ).mul (by unfold fieldSum; fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (show 0 ≤ B.attenuation a θ x from (Real.exp_pos _).le)
      (sq_nonneg _)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (B.atten_upper a θ x) (sq_nonneg _)

/-- RSD including simultaneous attenuation and arbitrary phase shifts.
No loss depends on the number of attenuated factors. -/
theorem atten_risk (h : B.Grounded) (ha : 0 ≤ a) (ha' : a ≤ B.activity)
    (u : ι → ℝ) (m : ℝ) :
    (∫ x, B.attenuation a θ x) * (∫ x, (fieldSum u x)^2 ∂B.law) ≤
      ∫ x, B.attenuation a θ x * (fieldSum u x - m)^2 := by
  have hw : Measurable (fieldSum u) := by unfold fieldSum; fun_prop
  have ht := (B.attenuation_cont a θ).measurable
  have hv := B.weight_cont.measurable
  rw [B.eval,← mul_div_assoc, div_le_iff₀ (B.Z_pos h)]
  have hi : Integrable (fun x => B.weight x * (fieldSum u x)^2) volume := by
    simpa only [sub_zero] using B.raw_square h u 0
  refine (replica_real ι).cross (ht.mul ((hw.sub measurable_const).pow_const 2)) ht
    hv (hv.mul (hw.pow_const 2)) (B.atten_square a θ h u m) (B.atten_int a θ h)
      (B.weight_int h) hi ?_
  intro c
  have hk := (B.attenuation_psd a θ ha ha' c).diag
    (fun x => 2*fieldSum u x+fieldSum u c-m)
  convert hk using 1
  funext v w
  simp only [fieldSum,Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  ring

def sensor (y : ι → ℝ) := Real.exp (∑ i, a i * Real.cos (y i + θ i))

lemma sensor_upper (y : ι → ℝ) : sensor a θ y ≤ Real.exp (∑ i, |a i|) := by
  rw [sensor,Real.exp_le_exp]
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem bare_risk (h : B.Grounded) (ha : 0 ≤ a) (ha' : a ≤ B.activity)
    (u : ι → ℝ) (m : ℝ) :
    (∫ x, sensor a θ x ∂B.bare.law) * (∫ x, (fieldSum u x)^2 ∂B.law) ≤
      ∫ x, sensor a θ x * (fieldSum u x - m)^2 ∂B.bare.law := by
  have he (x : ι → ℝ) : B.bare.weight x * sensor a θ x = B.attenuation a θ x := by
    rw [B.bare_weight,sensor, attenuation,← Real.exp_add]
    congr 1
    ring
  rw [B.bare.eval,B.bare.eval,div_mul_eq_mul_div, div_le_div_iff_of_pos_right
    (B.bare.Z_pos h)]
  simp only [← mul_assoc,he]
  exact B.atten_risk a θ h ha ha' u m

lemma lower_activity {D : RealBox ι} (he : D.q = B.q)
    (hb : B.Grounded) (hd : D.Grounded) (ha : 0 ≤ D.activity) (ha' : D.activity ≤ B.activity)
    (u : ι → ℝ) :
    (∫ x,(fieldSum u x)^2 ∂B.law) ≤ ∫ x,(fieldSum u x)^2 ∂D.law := by
  have ht := B.atten_risk D.activity 0 hb ha ha' u 0
  have he' : B.attenuation D.activity 0 = D.weight := by
    ext x
    simp [attenuation,weight,phaseSum,he]
  rw [D.eval,le_div_iff₀ (D.Z_pos hd),mul_comm]
  simpa only [Z,he',sub_zero] using ht

end Debye.RealBox

