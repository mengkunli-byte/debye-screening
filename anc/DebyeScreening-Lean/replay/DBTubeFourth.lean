import DBTubeLaw

/-! Uniform second and fourth moments for real charges under the
genuinely pinned (lower-dimensional) Gaussian law. -/
open MeasureTheory Finset ProbabilityTheory
open scoped Classical
noncomputable section
namespace Debye.Tube
open RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι) (I : ι → Prop)

lemma exp_int (h : B.Grounded) (l : Module.Dual ℝ (InPatch I)) (t : ℝ) :
    Integrable (fun u => Real.exp (t*l u)) (law B I) := by
  by_contra hn
  exact (Real.exp_pos _).ne' ((mgf_eq B I h l t).symm.trans (integral_undef hn))

lemma exp_fourth (x : ℝ) :
    x^4 ≤ 24 * (Real.exp x + Real.exp (-x)) := by
  have ht := Real.pow_div_factorial_le_exp |x| (abs_nonneg _) 4
  rw [show |x|^4=x^4 by rw [←show (2*2) = 4 by decide,pow_mul,sq_abs,pow_mul]] at ht
  norm_num [Nat.factorial] at ht
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at ht
    linarith only [ht,Real.exp_pos (-x)]
  rw [abs_of_nonpos hx] at ht
  linarith only [ht,Real.exp_pos x]

lemma fourth (h : B.Grounded) (l : Module.Dual ℝ (InPatch I)) {D C : ℝ}
    (hD : 0 < D) (hC : var B I l ≤ C * D^2) :
    Integrable (fun u => (l u)^4) (law B I) ∧
    (∫ u,(l u)^4 ∂law B I) ≤ 48 * Real.exp (C/2) * D^4 := by
  have hi := exp_int B I h l D⁻¹
  have hj := exp_int B I h l (-D⁻¹)
  have ht (u : InPatch I) : (l u)^4 ≤ (D^4*24)*(Real.exp (D⁻¹*l u)+Real.exp (-D⁻¹*l u)) := by
    rw [neg_mul,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (exp_fourth _) (by positivity))
    rw [←mul_pow,←mul_assoc,mul_inv_cancel₀ hD.ne',one_mul]
  have hc := l.continuous_of_finiteDimensional
  have he := (hi.add hj).const_mul (D^4*24)
  have hk : Integrable (fun u => (l u)^4) (law B I) := he.mono'
    (by fun_prop) (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (l u)^4)]
      exact ht u)
  refine ⟨hk,(integral_mono hk he ht).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hj]
  change _ * (mgf l _ D⁻¹ + mgf l _ (-D⁻¹)) ≤ _
  rw [mgf_eq B I h,mgf_eq B I h,neg_sq]
  have hv : var B I l * (D⁻¹)^2 ≤ C := by
    rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact hC
  have hu := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv zero_le_two)
  apply (mul_le_mul_of_nonneg_left (add_le_add hu hu) (by positivity : 0 ≤ D^4*24)).trans_eq
  ring

lemma sq_int (h : B.Grounded) (l : Module.Dual ℝ (InPatch I)) :
    Integrable (fun u => (l u)^2) (law B I) := by
  have := prob B I h
  have hc := l.continuous_of_finiteDimensional
  have hi := (fourth B I h l (C:=var B I l) (D:=1) (by norm_num) (by simp)).1
  apply (hi.add (integrable_const (1:ℝ))).mono' (by fun_prop)
  filter_upwards with u
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (l u))]
  nlinarith [sq_nonneg ((l u)^2 - 1)]

lemma mul_int (h : B.Grounded) (l m : Module.Dual ℝ (InPatch I)) :
    Integrable (fun u => l u*m u) (law B I) := by
  have hc := l.continuous_of_finiteDimensional
  have hd := m.continuous_of_finiteDimensional
  apply ((sq_int B I h l).add (sq_int B I h m)).mono' (by fun_prop)
  filter_upwards with u
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by simp only [Pi.add_apply];nlinarith [sq_nonneg (l u+m u)],
    by simp only [Pi.add_apply];nlinarith [sq_nonneg (l u-m u)]⟩

theorem second_cross (h : B.Grounded) (l m : Module.Dual ℝ (InPatch I)) :
    (∫ u,l u*m u ∂law B I) = l (res B I m) := by
  have he : res B I (l+m) = res B I l + res B I m := by
    apply (form_bijective B I h).1
    rw [map_add,res_eq B I h,res_eq B I h,res_eq B I h]
  have hx := second B I h (l+m)
  have hh (u : InPatch I) : ((l+m) u)^2 = (l u)^2 + (m u)^2 + 2*(l u*m u) := by
    rw [LinearMap.add_apply];ring
  simp_rw [hh] at hx
  have hi := sq_int B I h l
  have hj := sq_int B I h m
  have hu : Integrable (fun u => (l u)^2+(m u)^2) (law B I) := hi.add hj
  rw [integral_add hu ((mul_int B I h l m).const_mul 2),integral_add hi hj,
    integral_const_mul,second B I h,second B I h] at hx
  simp only [var,he,LinearMap.add_apply,map_add,res_symm B I h m l] at hx
  linarith only [hx]

theorem fourth_cross (h : B.Grounded) (l m : Module.Dual ℝ (InPatch I)) {D C : ℝ}
    (hD : 0 < D) (hC : var B I l ≤ C * D^2) (hC' : var B I m ≤ C * D^2) :
    Integrable (fun u => (l u*m u)^2) (law B I) ∧
    (∫ u,(l u*m u)^2 ∂law B I) ≤ 96 * Real.exp (C/2) * D^4 := by
  have hc := l.continuous_of_finiteDimensional
  have hd := m.continuous_of_finiteDimensional
  obtain ⟨hi,hei⟩ := fourth B I h l hD hC
  obtain ⟨hj,hej⟩ := fourth B I h m hD hC'
  have ht (u : InPatch I) : (l u*m u)^2 ≤ (l u)^4+(m u)^4 := by
    nlinarith [sq_nonneg ((l u)^2-(m u)^2)]
  have hk : Integrable (fun u => (l u*m u)^2) (law B I) := (hi.add hj).mono'
    (by fun_prop) (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact ht u)
  refine ⟨hk,(integral_mono hk (hi.add hj) ht).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hj]
  linarith only [hei,hej]

end Debye.Tube
