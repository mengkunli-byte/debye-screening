import DBTesting

/-! Dual Lᵖ control of the mixed Fourier density by the doubled pure one.
The right-hand side has no smooth insertion and has exactly cancelling total
marked charge, so the Haar factor is one on both free walls. -/
open MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Debye.Testing
variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
 {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure A} [IsFiniteMeasure ν]
 {L : Ω → ℂ} {Y : Ω → A → ℂ} {p M : ℝ}

def dual (p : ℝ) (z : ℂ) := ‖z‖^(p-2) • conj z

lemma dual_meas (p : ℝ) : Measurable (dual p) := by
  exact (measurable_id.norm.pow_const (p-2)).smul
    (show Measurable (fun z : ℂ => conj z) by fun_prop)

lemma dual_pair (hp : 1 < p) (z : ℂ) :
    dual p z * z = ((‖z‖^p : ℝ):ℂ) := by
  by_cases h : z = 0
  · simp [h,dual,Real.zero_rpow (by linarith : p ≠ 0)]
  rw [dual,Complex.real_smul,mul_assoc,Complex.conj_mul',← Complex.ofReal_pow,
    ←Complex.ofReal_mul,←Real.rpow_two,←Real.rpow_add (norm_pos_iff.mpr h),sub_add_cancel]

lemma dual_norm (hp : 1 < p) (z : ℂ) : ‖dual p z‖ = ‖z‖ ^ (p-1) := by
  by_cases h : z = 0
  · simp [h,dual,Real.zero_rpow (sub_pos.mpr hp).ne']
  rw [dual,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖z‖^(p-2)),
    Complex.norm_conj,← Real.rpow_add_one (norm_pos_iff.mpr h).ne',
    show p-2+1=p-1 by ring]

lemma joint_meas (μ : Measure Ω) [IsProbabilityMeasure μ] (hL : Measurable L)
    (hY : Measurable (Function.uncurry Y)) : Measurable (jointK μ L Y) :=
  ((hL.comp measurable_fst).mul hY).stronglyMeasurable.integral_prod_left'.measurable

lemma pure_meas (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hY : Measurable (Function.uncurry Y)) : Measurable (pureK μ Y) := by
  have h : Measurable (fun z : Ω × A × A => Y z.1 z.2.1 * conj (Y z.1 z.2.2)) :=
    (hY.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      ((show Continuous (fun z : ℂ => conj z) by fun_prop).measurable.comp
        (hY.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  exact h.stronglyMeasurable.integral_prod_left'.measurable

omit [MeasurableSpace A] in
lemma joint_dom (μ : Measure Ω) [IsProbabilityMeasure μ] (h₁ : ∀ ω, ‖L ω‖ = 1)
    (hM : ∀ ω x, ‖Y ω x‖ ≤ M) (x : A) : ‖jointK μ L Y x‖ ≤ M := by
  apply (norm_integral_le_of_norm_le (integrable_const M) ?_).trans
  · simp
  exact ae_of_all _ (fun ω => by rw [norm_mul,h₁,one_mul];exact hM ω x)

omit [MeasurableSpace A] in
lemma pure_dom (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hM : ∀ ω x, ‖Y ω x‖ ≤ M) (x : A × A) : ‖pureK μ Y x‖ ≤ M*M := by
  apply (norm_integral_le_of_norm_le (integrable_const (M*M)) ?_).trans
  · simp
  apply ae_of_all
  intro ω
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul (hM ω _) (hM ω _) (norm_nonneg _) ((norm_nonneg _).trans (hM ω x.1))

lemma rpow_int (ν : Measure A) [IsFiniteMeasure ν] (hp : 0 < p) {F : A → ℂ}
    (hf : Measurable F) (h : ∀ x, ‖F x‖ ≤ M) :
    Integrable (fun x => ‖F x‖ ^ p) ν := by
  refine (integrable_const (M^p)).mono' (hf.norm.pow_const p).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (h x) hp.le

lemma conjugate_cancel {q a b : ℝ} (hq : p.HolderConjugate q)
    (h : a^2 ≤ b/p + (a*a)/q) : a^2 ≤ b := by
  apply le_of_mul_le_mul_left _ hq.inv_pos
  linarith only [h,congrArg (fun t => a^2*t) hq.inv_add_inv_eq_one.symm,
    div_eq_inv_mul b p, div_eq_inv_mul (a*a) q]

theorem mixed (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure A) [IsFiniteMeasure ν]
    (hp : 1 < p) (hL : Measurable L) (h₁ : ∀ ω, ‖L ω‖ = 1)
    (hY : Measurable (Function.uncurry Y)) (hM : ∀ ω x, ‖Y ω x‖ ≤ M) :
    (∫ x, ‖jointK μ L Y x‖ ^ p ∂ν)^2 ≤
      ∫ x, ‖pureK μ Y x‖ ^ p ∂ν.prod ν := by
  let q := p.conjExponent
  have hq : p.HolderConjugate q := .conjExponent hp
  let F := jointK μ L Y
  let W x := dual p (F x)
  have hW : Measurable W := (dual_meas p).comp (joint_meas μ hL hY)
  have hB (x : A) : ‖W x‖ ≤ M^(p-1) := by
    rw [show W x = dual p (F x) from rfl,dual_norm hp]
    exact Real.rpow_le_rpow (norm_nonneg _) (joint_dom μ h₁ hM x) (sub_pos.mpr hp).le
  have ht := test (μ:=μ) ν hL h₁ hY hM hW hB
  have hs (x) : W x * jointK μ L Y x = ((‖jointK μ L Y x‖ ^ p : ℝ):ℂ) := dual_pair hp _
  simp_rw [hs] at ht
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  have hP := rpow_int (ν.prod ν) hq.pos (pure_meas μ hY) (pure_dom μ hM)
  have hF := rpow_int ν hq.pos (joint_meas μ hL hY) (joint_dom μ h₁ hM)
  let R (x : A × A) := ‖pureK μ Y x‖^p/p + (‖F x.1‖^p*‖F x.2‖^p)/q
  have hI : Integrable R (ν.prod ν) := (hP.div_const p).add ((hF.mul_prod hF).div_const q)
  apply conjugate_cancel hq
  have ht' := norm_integral_le_of_norm_le (f:=fun z => W z.1 * conj (W z.2) * pureK μ Y z)
    hI (ae_of_all _ fun z => by
      rw [norm_mul,norm_mul,Complex.norm_conj,mul_comm _ ‖pureK μ Y z‖]
      apply (Real.young_inequality_of_nonneg (norm_nonneg _) (by positivity) hq).trans
      unfold R W
      rw [dual_norm hp,dual_norm hp,Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (norm_nonneg _),← Real.rpow_mul (norm_nonneg _),hq.sub_one_mul_conj])
  apply (ht.trans ht').trans
  unfold R
  rw [integral_add (hP.div_const p) ((hF.mul_prod hF).div_const q),integral_div,
    integral_div, integral_prod_mul (fun x => ‖jointK μ L Y x‖^p) (fun x => ‖jointK μ L Y x‖^p)]

end Debye.Testing
