import DBAngleWalls

/-! An exponentially integrable envelope pays simultaneously for an
arbitrary fixed number of moving marks and a moving Gibbs normalizer. -/
open MeasureTheory Filter Topology Finset Set
noncomputable section
namespace Debye.Angular
variable {ι Ω : Type} [MeasurableSpace Ω] {δ : ℝ}

lemma prod_diff (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (t : Finset ι)
    (a b : ι → ℂ) (h : ∀ i, ‖a i-b i‖ ≤ δ) :
    ‖∏ i ∈ t,a i - ∏ i ∈ t,b i‖ ≤
      δ * ((2:ℝ)^t.card - 1) * ∏ i ∈ t, Real.exp ‖b i‖ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hn ih =>
    have hb : 1 ≤ Real.exp ‖b i‖ := Real.one_le_exp (norm_nonneg _)
    have ha : ‖a i‖ ≤ 2 * Real.exp ‖b i‖ := by
      have h₀ := norm_sub_norm_le (a i) (b i)
      linarith [h i,Real.add_one_le_exp ‖b i‖]
    have ht : ‖∏ j ∈ t,b j‖ ≤ ∏ j ∈ t, Real.exp ‖b j‖ := by
      rw [norm_prod]
      exact prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => by linarith [Real.add_one_le_exp ‖b j‖]
    rw [prod_insert hn,prod_insert hn,prod_insert hn,card_insert_of_notMem hn,pow_succ]
    rw [show a i * ∏ j ∈ t,a j - b i * ∏ j ∈ t,b j =
      (a i - b i) * ∏ j ∈ t,b j + a i * (∏ j ∈ t,a j - ∏ j ∈ t,b j) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    have hc := (h i).trans (le_mul_of_one_le_right hδ hb)
    exact (add_le_add (mul_le_mul hc ht (norm_nonneg _) (by positivity))
      (mul_le_mul ha ih (norm_nonneg _) (by positivity))).trans_eq (by ring)

lemma exp_cost {h : ℝ} (h1 : δ ≤ 1) (hh : |h| ≤ δ) : |Real.exp h - 1| ≤ 2 * δ := by
  have hm := Real.abs_exp_sub_one_sub_id_le (hh.trans h1)
  have h₂ : h^2 ≤ |h| := by nlinarith [sq_abs h,abs_nonneg h]
  rw [abs_le] at hm ⊢
  constructor <;> linarith [le_abs_self h,neg_le_abs h]

lemma ratio_error {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {e X Y g : Ω → ℝ} (he : Measurable e) (hx : Measurable X) (hy : Measurable Y)
    (hg : Integrable g ρ) (hb : ∀ x,|X x| ≤ g x)
    {A : ℝ} (ha : 0 ≤ A) (hδ : 0 ≤ δ) (h1 : δ ≤ 1/4)
    (hd : ∀ x, |e x| ≤ δ) (hu : ∀ x, |Y x-X x| ≤ δ*A*g x) :
    |(∫ x,Y x ∂ρ.tilted e) - ∫ x,X x ∂ρ| ≤
      2*δ*(3*A+4) * ∫ x,g x ∂ρ := by
  have h₀ := h1.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have hp (x) : |Real.exp (e x) - 1| ≤ 2 * δ := exp_cost h₀ (hd x)
  have he₃ (x) : |Real.exp (e x)| ≤ 3 := by
    rw [abs_of_pos (Real.exp_pos _)]
    linarith [(abs_le.mp (hp x)).2]
  have hX : Integrable X ρ := hg.mono' hx.aestronglyMeasurable (ae_of_all _ hb)
  have he' : Integrable (fun x => Real.exp (e x)) ρ :=
    (integrable_const (3:ℝ)).mono' he.exp.aestronglyMeasurable (ae_of_all _ he₃)
  let Z := ∫ x,Real.exp (e x) ∂ρ
  have hz : |Z-1| ≤ 2*δ := by
    have u := norm_integral_le_of_norm_le (f:=fun x => Real.exp (e x)-1)
      (integrable_const (μ:=ρ) (2*δ)) (ae_of_all _ hp)
    simpa [integral_sub he' (integrable_const (1:ℝ)),Z] using u
  have hpos : 1/2 ≤ Z := by linarith [(abs_le.mp hz).1]
  have hbound (x) : ‖Y x * Real.exp (e x)-X x*Z‖ ≤ δ*(3*A+4)*g x := by
    rw [show Y x * Real.exp (e x)-X x*Z =
      (Y x-X x)*Real.exp (e x)+X x*(Real.exp (e x)-Z) by ring]
    refine (norm_add_le ..).trans ?_
    simp only [Real.norm_eq_abs,abs_mul]
    have hdiff : |Real.exp (e x)-Z| ≤ 4*δ := by
      rw [abs_le]; constructor <;> linarith [abs_le.mp (hp x),abs_le.mp hz]
    exact (add_le_add (mul_le_mul (hu x) (he₃ x) (abs_nonneg _) ((abs_nonneg _).trans (hu x)))
      (mul_le_mul (hb x) hdiff (abs_nonneg _) ((abs_nonneg _).trans (hb x)))).trans_eq (by ring)
  let H := fun x => Y x * Real.exp (e x) - X x*Z
  have hH : Integrable H ρ := (hg.const_mul _).mono'
    ((hy.mul he.exp).sub (hx.mul_const _)).aestronglyMeasurable (ae_of_all _ hbound)
  have hY : Integrable (fun x => Y x * Real.exp (e x)) ρ := by
    exact (hH.add (hX.mul_const Z)).congr (ae_of_all _ fun x => sub_add_cancel _ _)
  have hq := norm_integral_le_of_norm_le (f:=H) (hg.const_mul _) (ae_of_all _ hbound)
  unfold H at hq
  rw [integral_sub hY (hX.mul_const Z),integral_mul_const,integral_const_mul,
    Real.norm_eq_abs] at hq
  have hpZ : 0 < Z := by linarith
  rw [tilt_eq,average,div_sub' hpZ.ne',abs_div,abs_of_pos hpZ,div_le_iff₀ hpZ]
  rw [mul_comm Z (∫ x,X x ∂ρ)]
  apply hq.trans
  have hgp := integral_nonneg (μ:=ρ) (f:=g) (fun x => (abs_nonneg _).trans (hb x))
  exact le_trans (le_of_eq (by ring : δ * (3*A+4) * (∫ x,g x ∂ρ) =
    2 * δ * (3*A+4) * (∫ x,g x ∂ρ) * (1/2))) (mul_le_mul_of_nonneg_left hpos (by positivity))

end Debye.Angular
