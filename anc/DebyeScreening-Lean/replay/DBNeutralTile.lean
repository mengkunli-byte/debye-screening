import DBTile

/-! Tests comparing one cell with a global mean are truly neutral.
They cost at most the susceptibility divided by the cell area; no
control of the unwrapped global mean is needed. -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Debye.Cross

variable {ι : Type} [Fintype ι] {I E : Finset ι} {μ : Measure (ι → ℝ)}
    {C : ℝ}

def flatCoef (I : Finset ι) (i : ι) : ℝ := if i ∈ I then (I.card:ℝ)⁻¹ else 0
def mean (I : Finset ι) (v : ι → ℝ) := (∑ i ∈ I, v i) / (I.card:ℝ)

omit [Fintype ι] in
lemma mean_meas (I : Finset ι) : Measurable (mean I) :=
  (Finset.measurable_sum I (fun i _ => measurable_pi_apply i)).div_const _

lemma flatCoef_apply (I : Finset ι) (v : ι → ℝ) :
    (∑ i, v i * flatCoef I i) = mean I v := by
  simp only [flatCoef,mean,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,
    univ_inter,←sum_mul,div_eq_mul_inv]

lemma flatCoef_sum (hi : 0 < I.card) : (∑ i, flatCoef I i) = 1 := by
  simp only [flatCoef,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

lemma flatCoef_inner (hi : 0 < I.card) (he : I ⊆ E) :
    (∑ i, flatCoef I i * flatCoef E i) = (E.card:ℝ)⁻¹ := by
  have h (i : ι) : flatCoef I i * flatCoef E i = flatCoef I i*(E.card:ℝ)⁻¹ := by
    by_cases hx : i ∈ I
    · simp [flatCoef,hx,he hx]
    · simp [flatCoef,hx]
  simp only [h,←sum_mul,flatCoef_sum hi,one_mul]

lemma mean_contrast (hi : 0 < I.card) (he : I ⊆ E) :
    (∑ i, (flatCoef I i - flatCoef E i)^2) ≤ (I.card:ℝ)⁻¹ := by
  have hp : 0 < E.card := hi.trans_le (card_le_card he)
  have hh i : (flatCoef I i - flatCoef E i)^2 =
      flatCoef I i * flatCoef I i - 2*(flatCoef I i * flatCoef E i) + flatCoef E i * flatCoef E i := by ring
  simp only [hh,sum_add_distrib,sum_sub_distrib,←mul_sum,flatCoef_inner hi (Subset.refl I),
    flatCoef_inner hi he,flatCoef_inner hp (Subset.refl E)]
  linarith [show 0 ≤ (E.card:ℝ)⁻¹ by positivity]

structure NeutralChi (μ : Measure (ι → ℝ)) (E : Finset ι) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ u : ι → ℝ, (∀ i, i ∉ E → u i = 0) → ∑ i, u i = 0 →
    Integrable (fun v => (∑ i, v i * u i)^2) μ ∧
    (∫ v, (∑ i, v i * u i)^2 ∂μ) ≤ C*∑ i, (u i)^2

lemma NeutralChi.diff (h : NeutralChi μ E C) (hi : 0 < I.card) (he : I ⊆ E) :
    Integrable (fun v => (mean I v-mean E v)^2) μ ∧
    (∫ v, (mean I v-mean E v)^2 ∂μ) ≤ C/I.card := by
  have hp : 0 < E.card := hi.trans_le (card_le_card he)
  have hb := h.bound (fun i => flatCoef I i - flatCoef E i)
    (fun i hs => by simp [flatCoef,hs,show i ∉ I from fun h => hs (he h)])
    (by rw [sum_sub_distrib,flatCoef_sum hi,flatCoef_sum hp,sub_self])
  simp only [mul_sub,sum_sub_distrib,flatCoef_apply] at hb
  rw [div_eq_mul_inv]
  exact ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_left (mean_contrast hi he) h.nonneg)⟩

end Debye.Cross
