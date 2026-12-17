import DBTestKernel

/-! A Cauchy--Schwarz transfer on two copies of the marked configuration.
The normalizing amplitude can be arbitrarily large but fixed at this step. -/
open MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Debye.Testing
variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
 {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure A} [IsFiniteMeasure ν]
 {L : Ω → ℂ} {Y : Ω → A → ℂ} {W : A → ℂ} {M B : ℝ}

lemma cauchy (Z : Ω → ℂ) (hz : Measurable Z) (hb : ∀ ω, ‖Z ω‖ ≤ M) :
    ‖∫ ω, Z ω ∂μ‖ ^ 2 ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
  have hi : Integrable Z μ := (integrable_const M).mono' hz.aestronglyMeasurable
    (ae_of_all _ hb)
  have hi' : Integrable (fun ω => ‖Z ω‖ ^ 2) μ :=
    (integrable_const (M^2)).mono' (hz.norm.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb ω) _)
  let t := ∫ ω, ‖Z ω‖ ∂μ
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm Z) 2).trans
  have h : ∀ ω, 2*t*‖Z ω‖ - t^2 ≤ ‖Z ω‖^2 := fun ω => by nlinarith [sq_nonneg (‖Z ω‖-t)]
  have h' := integral_mono ((hi.norm.const_mul (2*t)).sub (integrable_const (t^2))) hi' h
  simp only [Pi.sub_apply] at h'
  rw [integral_sub (hi.norm.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at h'
  change t^2 ≤ _
  change 2*t*t-t^2 ≤ _ at h'
  linarith

lemma test (ν : Measure A) [IsFiniteMeasure ν]
    (hL : Measurable L) (h₁ : ∀ ω, ‖L ω‖ = 1)
    (hY : Measurable (Function.uncurry Y)) (hM : ∀ ω x, ‖Y ω x‖ ≤ M)
    (hW : Measurable W) (hB : ∀ x, ‖W x‖ ≤ B) :
    ‖∫ x, W x * jointK μ L Y x ∂ν‖ ^ 2 ≤
    ‖∫ z, W z.1 * conj (W z.2) * pureK μ Y z ∂ν.prod ν‖ := by
  let Z ω := ∫ x, W x * Y ω x ∂ν
  let V := fun ω x => W x * (L ω * Y ω x)
  have hv : Measurable (Function.uncurry V) :=
    (hW.comp measurable_snd).mul ((hL.comp measurable_fst).mul hY)
  have hi : Integrable (Function.uncurry V) (μ.prod ν) :=
    (integrable_const (B*M)).mono' hv.aestronglyMeasurable (ae_of_all _ fun ⟨ω,x⟩ => by
      simp only [Function.uncurry,V,norm_mul,h₁,one_mul]
      exact mul_le_mul (hB x) (hM ω x) (norm_nonneg _) ((norm_nonneg _).trans (hB x)))
  have hv' : (∫ x, W x * jointK μ L Y x ∂ν) = ∫ ω, L ω * Z ω ∂μ := by
    simp only [jointK,← integral_const_mul]
    rw [←integral_integral_swap hi]
    simp only [V,Z,←integral_const_mul,mul_left_comm (W _)]
  have hz : Measurable Z :=
    ((hW.comp measurable_snd).mul hY).stronglyMeasurable.integral_prod_right'.measurable
  have hzb (ω : Ω) : ‖L ω * Z ω‖ ≤ ∫ _ : A, B*M ∂ν := by
    rw [norm_mul,h₁,one_mul]
    refine norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul (hB x) (hM ω x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))
  rw [hv']
  apply (cauchy _ (hL.mul hz) hzb).trans
  simp only [Pi.mul_apply,norm_mul,h₁,one_mul]
  let D := fun ω (z : A × A) => W z.1 * conj (W z.2) * (Y ω z.1 * conj (Y ω z.2))
  have hm : Measurable (Function.uncurry D) := by
    apply Measurable.mul
    · fun_prop
    · apply Measurable.mul
      · exact hY.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      · exact (show Continuous (fun z : ℂ => conj z) by fun_prop).measurable.comp
          (hY.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hi' : Integrable (Function.uncurry D) (μ.prod (ν.prod ν)) :=
    (integrable_const (B*B*(M*M))).mono' hm.aestronglyMeasurable (ae_of_all _ fun ⟨ω,x,y⟩ => by
      simp only [Function.uncurry,D,norm_mul,RCLike.norm_conj]
      have h := (norm_nonneg _).trans (hB x)
      exact mul_le_mul
        (mul_le_mul (hB x) (hB y) (norm_nonneg _) h)
        (mul_le_mul (hM ω x) (hM ω y) (norm_nonneg _) ((norm_nonneg _).trans (hM ω x)))
        (by positivity) (by positivity))
  have he (ω : Ω) : (∫ z, D ω z ∂ν.prod ν) = ((‖Z ω‖^2 : ℝ):ℂ) := by
    unfold Z
    rw [Complex.ofReal_pow,←Complex.mul_conj',←integral_conj,
      ←integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with z
    unfold D
    rw [map_mul]
    ring
  simp only [pureK,←integral_const_mul]
  rw [← integral_integral_swap hi']
  simp_rw [he]
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

end Debye.Testing
