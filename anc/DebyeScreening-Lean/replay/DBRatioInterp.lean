import DBRatioProxy
import DBRatioMoment

/-! # A moment interpolation step at an arbitrary physical scale

The estimate is effective: second moment O(η²), bounded Gaussian
proxy imply fourth moment O(η), sufficient for geometric summation. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι) (a b : ι → ℝ)

lemma exp_sixth (x : ℝ) :
    x^6 ≤ 720 * (Real.exp x + Real.exp (-x)) := by
  have ht := Real.pow_div_factorial_le_exp |x| (abs_nonneg _) 6
  have he : |x|^6 = x^6 := by rw [←show (2*3) = 6 by decide,pow_mul,sq_abs,pow_mul]
  rw [he] at ht
  norm_num [Nat.factorial] at ht
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at ht
    linarith only [ht,Real.exp_pos (-x)]
  rw [abs_of_nonpos hx] at ht
  linarith only [ht,Real.exp_pos x]

lemma mixed_fourth (x : ℝ) {η : ℝ} (hη : 0 < η) :
    x^4 ≤ x^2 / η + η * 720 * (Real.exp x + Real.exp (-x)) := by
  have ht : x^4 ≤ x^2 / η + η * x^6 := by
    field_simp
    nlinarith only [sq_nonneg (x-η*x^3),sq_nonneg (x+η*x^3),sq_nonneg (x-2*η*x^3),sq_nonneg x]
  exact ht.trans (by rw [mul_assoc]; gcongr; exact exp_sixth x)

theorem field_mgf (h : B.Grounded) (hA : 0 ≤ B.activity) {V : ℝ}
    (hV : 0 ≤ V) (hp : ∀ x, (fieldSum a x)^2 ≤ V*B.q x) :
    Integrable (fun x => Real.exp (fieldSum a x) + Real.exp (-fieldSum a x)) B.law ∧
    (∫ x,Real.exp (fieldSum a x) + Real.exp (-fieldSum a x) ∂B.law) ≤
      2*Real.exp (V/2) := by
  have hs : B.dualVar (source a) ≤ max 0 V := by
    have hv := hp (B.solve (source a))
    rw [B.solve_q h] at hv
    have he : fieldSum a (B.solve (source a)) = B.dualVar (source a) := by
      rw [dualVar,source_apply]
      rfl
    rw [he] at hv
    by_contra! hh
    nlinarith only [hv, mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_max_right _ _) hh)
      (lt_of_le_of_lt (le_max_left _ _) hh)]
  have hu := B.activated_mgf h hA (source a) 1
  have hv := B.activated_mgf h hA (source a) (-1)
  rw [max_eq_right hV] at hs
  simp only [one_mul,neg_one_mul,neg_sq,one_pow,mul_one] at hu hv
  have he (x : ι → ℝ) : source a x = fieldSum a x := by rw [source_apply]; rfl
  simp only [he] at hu hv
  refine ⟨hu.1.add hv.1,?_⟩
  rw [integral_add hu.1 hv.1,two_mul]
  have hm := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hs zero_le_two)
  exact add_le_add (hu.2.trans hm) (hv.2.trans hm)

theorem fourth_interp (h : B.Grounded) (hA : 0 ≤ B.activity) {η V C : ℝ}
    (hη : 0 < η) (hV : 0 ≤ V) (hp : ∀ x, (fieldSum a x)^2 ≤ V * B.q x)
    (hs : (∫ x,(fieldSum a x)^2 ∂B.law) ≤ C * η^2) :
    B.fourth a ≤ (C + 1440 * Real.exp (V/2)) * η := by
  have hi := (fieldSum_mem a (B.coord_L2 h)).integrable_sq
  obtain ⟨hi',he⟩ := B.field_mgf a h hA hV hp
  refine (integral_mono (B.fourth_int a h)
      ((hi.div_const η).add (hi'.const_mul (η*720))) (fun x => mixed_fourth _ hη)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.div_const η) (hi'.const_mul _),integral_div,integral_const_mul]
  apply (add_le_add (div_le_div_of_nonneg_right hs hη.le)
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ η*720))).trans_eq
  field_simp
  ring

lemma fourth_step (h : B.Grounded) :
    B.fourth a ≤ 8 * (B.fourth (a-b) + B.fourth b) := by
  rw [fourth,fourth,fourth,←integral_add (B.fourth_int _ h) (B.fourth_int _ h),
    ←integral_const_mul]
  apply integral_mono (B.fourth_int _ h)
    (((B.fourth_int _ h).add (B.fourth_int _ h)).const_mul 8)
  intro x
  have he : fieldSum a x = fieldSum (a-b) x + fieldSum b x := by
    simp only [fieldSum,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_add_cancel]
  simp only [Pi.add_apply]
  rw [he]
  generalize fieldSum (a-b) x = a'
  generalize fieldSum b x = b'
  have ht : (a'+b')^2 ≤ 2*(a'^2 + b'^2) := by nlinarith [sq_nonneg (a'-b')]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) ht 2,sq_nonneg (a'^2-b'^2)]

end Debye.RealBox
