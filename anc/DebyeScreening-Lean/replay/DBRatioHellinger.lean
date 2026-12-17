import DBRatioSquareLaw
import DBRatioSq

/-! Derivative-free Cameron-Martin estimate.  Both endpoint second
moments are needed; there is no regularity assumption on the observable. -/
open MeasureTheory
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι)

def rootShift (y x : ι → ℝ) := Real.exp ((B.q x-B.q (x-y))/4)

lemma rootShift_cont (y : ι → ℝ) : Continuous (B.rootShift y) :=
  ((B.q_cont.sub (B.q_cont.comp (continuous_id.sub continuous_const))).div_const 4).rexp

theorem shift_ratio (y : ι → ℝ) (f : (ι → ℝ) → ℝ) :
    (∫ x, B.rootShift y x ^ 2 * f x ∂B.bare.law) =
      ∫ x, f (x+y) ∂B.bare.law := by
  rw [eval,eval,←integral_sub_right_eq_self (fun x => B.bare.weight x * f (x+y)) y]
  simp only [sub_add_cancel]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [bare_weight,bare_weight,rootShift,sq,←Real.exp_add,←mul_assoc,←Real.exp_add]
  congr 2
  ring

theorem overlap (h : B.Grounded) (y : ι → ℝ) :
    (∫ x,B.rootShift y x ∂B.bare.law) = Real.exp (-B.q y / 8) := by
  have he (x : ι → ℝ) : B.bare.weight x * B.rootShift y x =
      Real.exp (-B.q y / 8) * B.bare.weight (x + (-1/2:ℝ) • y) := by
    rw [bare_weight,bare_weight,rootShift,← Real.exp_add,← Real.exp_add,
      show x-y=x+(-1:ℝ) • y by simp [sub_eq_add_neg],B.q_add,B.q_add,
      B.q_smul,B.q_smul,B.polar_scale,B.polar_scale]
    simp only [smul_eq_mul]
    congr 1
    ring
  rw [eval]
  simp_rw [he]
  rw [integral_const_mul,integral_add_right_eq_self,RealBox.Z,mul_div_cancel_right₀]
  exact (B.bare.Z_pos h).ne'

lemma root_square (h : B.Grounded) (y : ι → ℝ) :
    SqBound B.bare.law (B.rootShift y) 1 := by
  have := B.bare.prob h
  have he := B.shift_ratio y (fun _ => 1)
  simp only [mul_one,integral_const,probReal_univ,one_smul] at he
  exact ⟨zero_le_one,(memLp_two_iff_integrable_sq
    (B.rootShift_cont y).aestronglyMeasurable).mpr
    (Integrable.of_integral_ne_zero (he.trans_ne one_ne_zero)),by rw [he,one_pow]⟩

theorem affinity (h : B.Grounded) (y : ι → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hy : B.q y ≤ R^2) :
    SqBound B.bare.law (fun x => B.rootShift y x - 1) (R/2) := by
  have := B.bare.prob h
  have hr := B.root_square h y
  have hm : MemLp (fun x => B.rootShift y x - 1) 2 B.bare.law :=
    hr.mem.sub (memLp_const _)
  refine ⟨by positivity,hm,?_⟩
  have hi : Integrable (fun x => 2 * B.rootShift y x) B.bare.law :=
    (hr.mem.integrable (by norm_num)).const_mul 2
  have hj : Integrable (fun x => B.rootShift y x ^ 2 - 2 * B.rootShift y x)
      B.bare.law := hr.int.sub hi
  simp only [sub_sq,mul_one,one_pow]
  rw [integral_add hj (integrable_const _),integral_sub hr.int hi,integral_const,
    probReal_univ,one_smul,integral_const_mul,B.overlap h]
  linarith only [hr.bound, Real.add_one_le_exp (-B.q y/8),hy]

theorem weighted_square (h : B.Grounded) (y : ι → ℝ) {f : (ι → ℝ) → ℝ} {M : ℝ}
    (hf : Measurable f) (hb : SqBound B.bare.law (fun x => f (x+y)) M) :
    SqBound B.bare.law (fun x => B.rootShift y x * f x) M := by
  have := B.bare.prob h
  have he := B.shift_ratio y (fun x => 1+f x^2)
  rw [integral_add (integrable_const _) hb.int,integral_const,probReal_univ,one_smul] at he
  have ht := Integrable.of_integral_ne_zero (he.trans_ne (ne_of_gt
    (add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg (fun _ => sq_nonneg _)))))
  refine ⟨hb.nn,(memLp_two_iff_integrable_sq
    (((B.rootShift_cont y).measurable.mul hf).aestronglyMeasurable)).mpr ?_,?_⟩
  · apply ht.mono' (((B.rootShift_cont y).measurable.mul hf).pow_const _).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Pi.mul_apply,mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  simp_rw [mul_pow]
  rw [B.shift_ratio y (fun x => f x^2)]
  exact hb.bound

theorem hellinger (h : B.Grounded) (y : ι → ℝ) {R M : ℝ} (hR : 0 ≤ R)
    (hy : B.q y ≤ R^2) {f : (ι → ℝ) → ℝ} (hf : Measurable f)
    (ha : SqBound B.bare.law f M) (hb : SqBound B.bare.law (fun x => f (x+y)) M) :
    |(∫ x,f (x+y) ∂B.bare.law) - (∫ x,f x ∂B.bare.law)| ≤ R*M := by
  have := B.bare.prob h
  have hw := B.weighted_square h y hf hb
  have he := (B.affinity h y hR hy).cs (hw.triangle ha)
  have hi : Integrable (fun x => B.rootShift y x ^ 2 * f x) B.bare.law := by
    have hi := (B.root_square h y).mem.integrable_mul hw.mem
    simpa only [sq,mul_assoc,Pi.mul_def] using hi
  simp_rw [show ∀ r f : ℝ,(r-1)*(r*f+f)=r^2*f-f from by intros;ring] at he
  rw [integral_sub hi (ha.mem.integrable (by norm_num)),B.shift_ratio] at he
  exact he.trans_eq (by ring)

end Debye.RealBox
