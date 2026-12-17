import DBLiftClip

/-! Uniform exponential moments for one rounded increment. -/
noncomputable section
open MeasureTheory
namespace Debye.Lift
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma add_price {f g : Ω → ℝ} (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hk : ∀ x, 0 ≤ g x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal a)
    (h' : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal b) :
    (∫⁻ x, ENNReal.ofReal (f x + g x) ∂μ) ≤ ENNReal.ofReal (a+b) := by
  simp_rw [ENNReal.ofReal_add (hn _) (hk _)]
  rw [lintegral_add_left hf.ennreal_ofReal,ENNReal.ofReal_add ha hb]
  exact add_le_add h h'

private lemma mul_price {f : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal b) :
    (∫⁻ x, ENNReal.ofReal (a*f x) ∂μ) ≤ ENNReal.ofReal (a*b) := by
  simp_rw [ENNReal.ofReal_mul ha]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right h _

theorem round_mgf (C : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {H G e₁ e₂ : Ω → ℝ}, Measurable H → Measurable e₁ → Measurable e₂ →
      (∀ s : ℝ, 0 < s →
        (∫⁻ x, ENNReal.ofReal (Real.exp (s*|H x|)) ∂μ) ≤
          ENNReal.ofReal (2*Real.exp (C*s^2))) →
      (∀ x, |e₁ x| ≤ Real.pi) → (∀ x, |e₂ x| ≤ Real.pi) →
      (∫⁻ x, ENNReal.ofReal |e₁ x| ∂μ) ≤ ENNReal.ofReal δ →
      (∫⁻ x, ENNReal.ofReal |e₂ x| ∂μ) ≤ ENNReal.ofReal δ →
      (∫⁻ x, ENNReal.ofReal ((G x-H x)^2) ∂μ) ≤ ENNReal.ofReal δ →
      (∫⁻ x, ENNReal.ofReal (Real.exp
        (t*(round ((clip A (G x)-H x-e₂ x+e₁ x)/(2*Real.pi))).natAbs)) ∂μ)
          ≤ ENNReal.ofReal 2 := by
  let A := |2*t+C*(2*t+1)^2|+4
  let u := Real.exp ((2*A+2)*t)
  let δ := (1/6:ℝ)/u
  have ha : 0 < A := by unfold A; positivity
  have hu : 0 < u := Real.exp_pos _
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨A,δ,ha,hd,?_⟩
  intro Ω _ μ _ H G e₁ e₂ hH h₁ h₂ hm he₁ he₂ hi hj hg
  have hs := mul_price (Real.exp_pos (2*t-A)).le (hm (2*t+1) (by positivity))
  have hw : Real.exp (2*t-A)*(2*Real.exp (C*(2*t+1)^2)) ≤ 1/2 := by
    rw [mul_left_comm,←Real.exp_add]
    have he : 2*t-A+C*(2*t+1)^2 ≤ -4 := by
      unfold A;linarith [le_abs_self (2*t+C*(2*t+1)^2)]
    have h4 : Real.exp (-4) ≤ 1/4 := by
      rw [Real.exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 4])
    linarith [(Real.exp_le_exp.mpr he).trans h4]
  have hu' : u*(δ+δ+δ) ≤ 1/2 := by unfold δ; field_simp; norm_num
  have h₀ : (∫⁻ _x, ENNReal.ofReal 1 ∂μ) ≤ ENNReal.ofReal 1 := by simp
  have hleft := add_price measurable_const (fun _ => zero_le_one)
    (fun _ => by positivity) zero_le_one (by positivity) h₀ hs
  have hright := mul_price hu.le (add_price (show Measurable (fun x => |e₁ x|+|e₂ x|) by fun_prop)
    (fun _ => by positivity) (fun _ => by positivity) (by positivity) hd.le
    (add_price (show Measurable (fun x => |e₁ x|) by fun_prop) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) hd.le hd.le hi hj) hg)
  have hfull := add_price (by fun_prop) (fun _ => by positivity)
    (fun _ => by positivity) (by positivity) (by positivity) hleft hright
  refine le_trans ?_ (hfull.trans (ENNReal.ofReal_le_ofReal (by linarith only [hu',hw])))
  exact lintegral_mono (fun x => ENNReal.ofReal_le_ofReal
    (round_price ht ha (he₁ x) (he₂ x)))

end Debye.Lift

#print axioms Debye.Lift.round_mgf
