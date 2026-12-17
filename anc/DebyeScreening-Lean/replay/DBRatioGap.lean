import DBRatioHellinger
open MeasureTheory Finset
noncomputable section
namespace Debye

theorem exp_gap (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ |x-y| * (Real.exp x + Real.exp y) := by
  have h (x y : ℝ) : Real.exp x - Real.exp y ≤ |x-y| * (Real.exp x + Real.exp y) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,add_sub_cancel] at h1
    linarith only [h1,mul_le_mul_of_nonneg_right (le_abs_self (x-y)) (Real.exp_pos x).le,
      mul_nonneg (abs_nonneg (x-y)) (Real.exp_pos y).le]
  apply abs_le.mpr
  refine ⟨?_,h x y⟩
  linarith only [show Real.exp y - Real.exp x ≤ |x-y| * (Real.exp x + Real.exp y) by
    rw [abs_sub_comm,add_comm];exact h y x]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : ℝ} {u v f : Ω → ℝ}

theorem weight_gap (hu : SqBound μ (fun x => Real.exp (u x)*f x) A)
    (hv : SqBound μ (fun x => Real.exp (v x)*f x) A)
    (h : SqBound μ (fun x => u x - v x) B) :
    |(∫ x,Real.exp (u x)*f x ∂μ) - ∫ x,Real.exp (v x)*f x ∂μ| ≤ B*(A+A) := by
  have hm := hu.mem.integrable (by norm_num)
  have hn := hv.mem.integrable (by norm_num)
  have hh := hu.triangle hv
  rw [←integral_sub hm hn]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hm.sub hn).abs
    (h.mem.abs.integrable_mul hh.mem.abs) ?_).trans (h.cs_abs hh))
  intro x
  change |Real.exp (u x)*f x - Real.exp (v x)*f x| ≤
    |u x-v x| * |Real.exp (u x)*f x + Real.exp (v x)*f x|
  rw [←sub_mul,←add_mul,abs_mul,abs_mul,abs_of_nonneg (add_nonneg
    (Real.exp_pos _).le (Real.exp_pos _).le),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_gap _ _) (abs_nonneg _)

theorem denominator (u : Ω → ℝ)
    (hu : SqBound μ (fun x => Real.exp (u x)) A)
    (ht : SqBound μ (fun x => Real.exp (-(u x))) A) :
    1 ≤ A*(∫ x,Real.exp (u x) ∂μ) := by
  have hr := hu.mem.integrable (by norm_num)
  have hs := ht.mem.integrable (by norm_num)
  let a := (∫ x,Real.exp (u x) ∂μ)
  let b := (∫ x,Real.exp (-(u x)) ∂μ)
  have ha : 0 ≤ a := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hb : b ≤ A := (le_abs_self _).trans ht.first
  have h (t : ℝ) : 0 ≤ b*(t*t) + 2*t + a := by
    have hm (x : Ω) : 0 ≤ Real.exp (-(u x))*(t*t) + 2*t + Real.exp (u x) := by
      apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (u x))
      have h1 : Real.exp (-(u x)) * Real.exp (u x) = 1 := by
        rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
      linarith only [sq_nonneg (t+Real.exp (u x)),congrArg (· * (t*t)) h1]
    have hi : Integrable (fun x => Real.exp (-(u x))*(t*t) + 2*t) μ :=
      (hs.mul_const _).add (integrable_const _)
    have hp : 0 ≤ ∫ x,Real.exp (-(u x))*(t*t) + 2*t + Real.exp (u x) ∂μ :=
      integral_nonneg hm
    rw [integral_add hi hr,integral_add (hs.mul_const _) (integrable_const _),
      integral_const,probReal_univ,one_smul,integral_mul_const] at hp
    exact hp
  have hy := discrim_le_zero h
  unfold discrim at hy
  exact le_trans (by linarith only [hy]) (mul_le_mul_of_nonneg_right hb ha)

lemma ratio_gap {x y a b c L M t : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (ha : 1 ≤ c*a) (hb : 1 ≤ c*b)
    (hy : |y| ≤ c*M) (hnum : |x-y| ≤ L*M*t) (hden : |a-b| ≤ L*t) :
    |x/a-y/b| ≤ (c + c^3)*L*M*t := by
  have hap : 0 < a := pos_of_mul_pos_right (zero_lt_one.trans_le ha) hc
  have hbp : 0 < b := pos_of_mul_pos_right (zero_lt_one.trans_le hb) hc
  have hu : 1 ≤ c^2 * (a*b) := by
    rw [sq,mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le ha hb
  have hx : |(x-y)/a| ≤ c * (L*M*t) := by
    rw [abs_div,abs_of_pos hap,div_le_iff₀ hap]
    exact hnum.trans (le_trans (by rw [one_mul]) ((mul_le_mul_of_nonneg_right ha
      (by positivity : 0 ≤ L*M*t)).trans_eq (by ring)))
  have hz : |y*(a-b)/(a*b)| ≤ c^2 * (c*M*(L*t)) := by
    rw [abs_div,abs_of_pos (mul_pos hap hbp),abs_mul,div_le_iff₀ (mul_pos hap hbp)]
    have hx := mul_le_mul hy hden (abs_nonneg _) (by positivity)
    exact hx.trans (le_trans (by rw [one_mul]) ((mul_le_mul_of_nonneg_right hu
      (by positivity : 0 ≤ c*M*(L*t))).trans_eq (by ring)))
  rw [show x/a-y/b = (x-y)/a-y*(a-b)/(a*b) by field_simp;ring]
  exact (abs_sub _ _).trans ((add_le_add hx hz).trans_eq (by ring))

end Debye
