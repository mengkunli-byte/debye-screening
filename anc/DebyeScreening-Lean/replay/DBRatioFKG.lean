import DBRatioFour
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # FKG in finite real dimension, with arbitrary integrable signed observables. -/
open MeasureTheory Filter
noncomputable section
namespace Debye

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Real density relative to an arbitrary reference measure. -/
def densityLaw (μ : Measure Ω) (ρ : Ω → ℝ) := μ.withDensity fun x => ENNReal.ofReal (ρ x)

/-- Normalized tilt. Statements about this law assume the normalizer is
finite and strictly positive; the conditions will be derived in applications. -/
def tilt (μ : Measure Ω) (ρ : Ω → ℝ) :=
  densityLaw μ (fun x => ρ x / (∫ z, ρ z ∂μ))

variable {ρ : Ω → ℝ}

lemma densityLaw_int (hp : 0 ≤ ρ) (hm : AEMeasurable ρ μ) (F : Ω → ℝ) :
    Integrable F (densityLaw μ ρ) ↔ Integrable (fun x => ρ x * F x) μ := by
  rw [densityLaw, integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

lemma densityLaw_eval (hp : 0 ≤ ρ) (hm : AEMeasurable ρ μ) (F : Ω → ℝ) :
    (∫ x, F x ∂densityLaw μ ρ) = ∫ x, ρ x * F x ∂μ := by
  rw [densityLaw, integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

lemma tilt_eval (hp : 0 ≤ ρ) (hm : AEMeasurable ρ μ) (F : Ω → ℝ) :
    (∫ x, F x ∂tilt μ ρ) = (∫ x, ρ x * F x ∂μ) / (∫ x, ρ x ∂μ) := by
  let Z := ∫ x, ρ x ∂μ
  rw [tilt, densityLaw_eval (ρ := fun x => ρ x / Z)
    (fun x => div_nonneg (hp _) (integral_nonneg hp)) (hm.div_const _) F]
  simp only [Z, div_mul_eq_mul_div, integral_div]

lemma tilt_prob (hp : 0 ≤ ρ) (hi : Integrable ρ μ) (hz : 0 < ∫ x, ρ x ∂μ) :
    IsProbabilityMeasure (tilt μ ρ) := by
  have : IsFiniteMeasure (tilt μ ρ) :=
    isFiniteMeasure_withDensity_ofReal (hi.div_const _).hasFiniteIntegral
  have h := tilt_eval hp hi.aemeasurable (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, div_self hz.ne'] at h
  refine ⟨?_⟩
  exact (ENNReal.toReal_eq_one_iff _).mp h

section FKG
variable [Lattice Ω]

/-- Lattice condition on the positive density, not an association assumption. -/
def MTP (ρ : Ω → ℝ) := ∀ x y, ρ x * ρ y ≤ ρ (x ⊔ y) * ρ (x ⊓ y)

theorem Four.density (h : Four μ) (hp : 0 ≤ ρ) (hm : AEMeasurable ρ μ) (ht : MTP ρ) :
    Four (densityLaw μ ρ) := by
  intro A B C D a b c d ia ib ic id h₀
  simp only [densityLaw_eval hp hm]
  apply h _ _ _ _ (fun x => mul_nonneg (hp _) (a _)) (fun x => mul_nonneg (hp _) (b _))
    (fun x => mul_nonneg (hp _) (c _)) (fun x => mul_nonneg (hp _) (d _))
    ((densityLaw_int hp hm _).mp ia) ((densityLaw_int hp hm _).mp ib)
    ((densityLaw_int hp hm _).mp ic) ((densityLaw_int hp hm _).mp id)
  intro x y
  convert mul_le_mul (ht x y) (h₀ x y) (mul_nonneg (a _) (b _)) (mul_nonneg (hp _) (hp _))
      using 1 <;> ring

omit [Lattice Ω] in
private lemma pospart_mul {A B : Ω → ℝ} (a : Integrable A μ) (b : Integrable B μ)
    (h : Integrable (A*B) μ) : Integrable (fun x => max (A x) 0 * max (B x) 0) μ := by
  apply h.abs.mono' (a.pos_part.aestronglyMeasurable.mul b.pos_part.aestronglyMeasurable)
  filter_upwards with x
  simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_nonneg (le_max_right (A x) 0), abs_of_nonneg (le_max_right (B x) 0)]
  exact mul_le_mul (max_le (le_abs_self _) (abs_nonneg _))
    (max_le (le_abs_self _) (abs_nonneg _)) (le_max_right _ _) (abs_nonneg _)

omit [Lattice Ω] [MeasurableSpace Ω] in
private lemma signed_sub {A : Ω → ℝ} : (fun x => max (A x) 0 - max (- A x) 0) = A := by
  funext x
  rcases le_total (A x) 0 with h|h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

theorem Four.assoc [IsProbabilityMeasure μ] (h : Four μ) : PosAssoc μ := by
  intro f g mf mg hf hg hfg
  let A (x) := max (f x) 0
  let B (x) := max (-f x) 0
  let C (x) := max (g x) 0
  let D (x) := max (-g x) 0
  have a : 0 ≤ A := fun _ => le_max_right _ _
  have b : 0 ≤ B := fun _ => le_max_right _ _
  have c : 0 ≤ C := fun _ => le_max_right _ _
  have d : 0 ≤ D := fun _ => le_max_right _ _
  have ma : Monotone A := fun _ _ l => max_le_max (mf l) le_rfl
  have mb : Antitone B := fun _ _ l => max_le_max (neg_le_neg (mf l)) le_rfl
  have mc : Monotone C := fun _ _ l => max_le_max (mg l) le_rfl
  have md : Antitone D := fun _ _ l => max_le_max (neg_le_neg (mg l)) le_rfl
  have ia : Integrable A μ := hf.pos_part
  have ib : Integrable B μ := hf.neg_part
  have ic : Integrable C μ := hg.pos_part
  have id : Integrable D μ := hg.neg_part
  have iac : Integrable (fun x => A x * C x) μ := pospart_mul hf hg hfg
  have iad : Integrable (fun x => A x * D x) μ :=
    pospart_mul hf hg.neg (by change Integrable (f * -g) μ; rw [mul_neg]; exact hfg.neg)
  have ibc : Integrable (fun x => B x * C x) μ :=
    pospart_mul hf.neg hg (by change Integrable (-f * g) μ; rw [neg_mul]; exact hfg.neg)
  have ibd : Integrable (fun x => B x * D x) μ :=
    pospart_mul hf.neg hg.neg (by change Integrable (-f * -g) μ; rw [neg_mul_neg]; exact hfg)
  have h₁ := h A C (fun x => A x * C x) (fun _ => 1) a c
    (fun x => mul_nonneg (a x) (c x)) (fun _ => zero_le_one) ia ic iac (integrable_const 1)
    (fun x y => by
      rw [mul_one]; exact mul_le_mul (ma le_sup_left) (mc le_sup_right) (c _) (a _))
  have h₂ := h B D (fun _ => 1) (fun x => B x * D x) b d
    (fun _ => zero_le_one) (fun x => mul_nonneg (b x) (d x)) ib id (integrable_const 1) ibd
    (fun x y => by
      rw [one_mul]; exact mul_le_mul (mb inf_le_left) (md inf_le_right) (d _) (b _))
  have h₃ := h (fun x => A x * D x) (fun _ => 1) A D
    (fun x => mul_nonneg (a x) (d x)) (fun _ => zero_le_one) a d iad (integrable_const 1) ia id
    (fun x y => by
      rw [mul_one]; exact mul_le_mul (ma le_sup_left) (md inf_le_left) (d _) (a _))
  have h₄ := h (fun x => B x * C x) (fun _ => 1) C B
    (fun x => mul_nonneg (b x) (c x)) (fun _ => zero_le_one) c b ibc (integrable_const 1) ic ib
    (fun x y => by
      rw [mul_one, mul_comm (B x)]; exact mul_le_mul (mc le_sup_left) (mb inf_le_left) (b _) (c _))
  simp only [integral_const, probReal_univ, one_smul, mul_one, one_mul] at h₁ h₂ h₃ h₄
  have hff : (fun x => A x - B x) = f := signed_sub
  have hgg : (fun x => C x - D x) = g := signed_sub
  have hprod : (fun x => A x * C x - A x * D x - (B x * C x - B x * D x)) =
      (fun x => f x * g x) := by
    funext x
    have hx := congrFun hff x
    have hy := congrFun hgg x
    change A x - B x = _ at hx
    change C x - D x = _ at hy
    rw [← hx, ← hy]
    ring
  unfold covar
  rw [← hprod, integral_sub (f := fun x => A x * C x - A x * D x) (g := fun x => B x * C x - B x * D x) (iac.sub iad) (ibc.sub ibd)]
  simp only [integral_sub iac iad, integral_sub ibc ibd]
  rw [← hff, ← hgg, integral_sub ia ib, integral_sub ic id]
  linarith only [h₁, h₂, h₃, h₄]

theorem Four.tilt_assoc (h : Four μ) (hp : 0 ≤ ρ) (hi : Integrable ρ μ)
    (hz : 0 < ∫ x, ρ x ∂μ) (ht : MTP ρ) : PosAssoc (tilt μ ρ) := by
  have := tilt_prob hp hi hz
  apply Four.assoc
  apply h.density (fun x => div_nonneg (hp x) hz.le) (hi.div_const _).aemeasurable
  intro x y
  rw [div_mul_div_comm, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (ht x y) (mul_self_nonneg _)

end FKG
end Debye

