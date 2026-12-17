import DBRatioDisplace

/-! §2.2 and §5.1. Comparison at zero and transfer to the common
conditional kernel. We only use positivity, not independence of events. -/
open MeasureTheory Finset
noncomputable section
namespace Debye

namespace Aligned
variable {Ω : Type} [AddCommGroup Ω] [MeasurableSpace Ω] {μ : Measure Ω}
  [SigmaFinite μ] {ι : Type} [Fintype ι]
  (A : Aligned ι) (T : Ω →+ (ι → ℝ)) (y θ : ι → ℝ)

/-- Release an arbitrary independent, symmetrically measured linear
coordinate z. This is the exact-pin analogue of a precision increase. -/
theorem pin {E : Type} [AddCommGroup E] [MeasurableSpace E] [MeasurableNeg E]
    (ν : Measure E) [ν.IsNegInvariant] (S : E →+ (ι → ℝ))
    (rep : Replica μ) (mT : Measurable T)
    (hi : ∀ u v, Integrable (A.fiber T u v) μ)
    (hu : Integrable (fun z => A.mass T (y + S z) θ μ) ν)
    (h0 : Integrable (fun z => A.mass T (S z) 0 μ) ν) :
    A.mass T y θ μ * (∫ z, A.mass T (S z) 0 μ ∂ν) ≤
      (∫ z, A.mass T (y + S z) θ μ ∂ν) * A.mass T 0 0 μ := by
  let f (z : E) := A.mass T (S z) 0 μ
  let g (z : E) := A.mass T (y + S z) θ μ
  have hf : Integrable f ν := h0
  have hg : Integrable g ν := hu
  have hpoint (z : E) : A.mass T y θ μ * (f z + f (-z)) ≤
      (g z + g (-z)) * A.mass T 0 0 μ := by
    unfold f g
    rw [map_neg, ← sub_eq_add_neg]
    exact A.displaced T y θ (S z) rep mT hi
  have bound := integral_mono ((hf.add hf.comp_neg).const_mul (A.mass T y θ μ))
    ((hg.add hg.comp_neg).mul_const (A.mass T 0 0 μ)) hpoint
  simp only [Pi.add_apply] at bound
  rw [integral_const_mul, integral_mul_const, integral_add hf hf.comp_neg,
    integral_add hg hg.comp_neg, integral_neg_eq_self, integral_neg_eq_self] at bound
  change A.mass T y θ μ * (∫ z, f z ∂ν) ≤ (∫ z, g z ∂ν) * A.mass T 0 0 μ
  linarith only [bound]

end Aligned

section
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- Conditional domination of a density at the origin. The normalization
of the two measures can differ. -/
theorem normalize_order {f g : Y → ℝ} {o : Y}
    (hf : Integrable f ν) (hg : Integrable g ν)
    (ih : 0 < ∫ y, f y ∂ν) (ig : 0 < ∫ y, g y ∂ν)
    (h : ∀ y, f y * g o ≤ g y * f o) :
    g o / (∫ y, g y ∂ν) ≤ f o / (∫ y, f y ∂ν) := by
  rw [div_le_div_iff₀ ig ih, mul_comm, mul_comm (f o)]
  rw [← integral_mul_const, ← integral_mul_const]
  exact integral_mono (hf.mul_const _) (hg.mul_const _) h

/-- The pointwise domination after normalization, with its sharp constant. -/
theorem max_at_zero {f g : Y → ℝ} {o : Y} {C : ℝ}
    (hg : 0 ≤ g) (ho : 0 < g o)
    (ih : 0 < ∫ y, f y ∂ν) (_ig : 0 < ∫ y, g y ∂ν)
    (h : ∀ y, f y * g o ≤ g y * f o)
    (hc : f o / (∫ y, f y ∂ν) ≤ C * (g o / (∫ y, g y ∂ν))) (y : Y) :
    f y / (∫ z, f z ∂ν) ≤ C * (g y / (∫ z, g z ∂ν)) := by
  have h' := mul_le_mul_of_nonneg_left hc (hg y)
  apply le_of_mul_le_mul_right _ ho
  refine le_trans ?_ (le_trans h' ?_)
  · rw [div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h y) ih.le
  · exact le_of_eq (by ring)

/-- Any common nonnegative conditional test, including a conditional
event probability involving independent edge randomness, transfers.
This does not require the two interior events to factor. -/
theorem kernel_transfer {f g H : Y → ℝ} {o : Y} {C : ℝ}
    (hg : 0 ≤ g) (ho : 0 < g o) (hH : ∀ y, 0 ≤ H y)
    (ih : 0 < ∫ y, f y ∂ν) (ig : 0 < ∫ y, g y ∂ν)
    (h : ∀ y, f y * g o ≤ g y * f o)
    (hc : f o / (∫ y, f y ∂ν) ≤ C * (g o / (∫ y, g y ∂ν)))
    (hfH : Integrable (fun y => f y * H y) ν)
    (hgH : Integrable (fun y => g y * H y) ν) :
    (∫ y, f y * H y ∂ν) / (∫ y, f y ∂ν) ≤
       C * ((∫ y, g y * H y ∂ν) / (∫ y, g y ∂ν)) := by
  rw [← integral_div, ← integral_div, ← integral_const_mul]
  apply integral_mono (hfH.div_const _) ((hgH.div_const _).const_mul _)
  intro y
  simp only [← div_mul_eq_mul_div, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (max_at_zero hg ho ih ig h hc y) (hH y)

end

end Debye
