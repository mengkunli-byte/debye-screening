import DBMassEnergyDrop
import DBMassTV

/-! Limit in the auxiliary quadratic mass *with the mesh fixed*.
The individual Ward observables need not be quotient-periodic. -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace Debye.Mass
open Grid RealBox

variable {n : ℕ} [NeZero n] {d h s t a b D U L T η R X y I : ℝ}

lemma contact_floor (p : Site n) (hd : 0 < d) (hs : 0 < s) (ha : 0 ≤ a) :
    spotTotal (freeLaw p d a) a ≤ spotTotal (box n d a s .N).law a := by
  have h₀ := freeLaw_prob p hd a
  have h₁ := (box n d a s .N).prob (tuned_ground hd hs (fun _ => a))
  apply sum_le_sum
  intro i _
  have he : ∑ j,(Pi.single i 1 : Heights n) j = 1 := by simp [Pi.single_apply]
  have hp := free_loss p hd ha le_rfl hs (Pi.single i 1) (Or.inr he)
  have hi (μ : Measure (Heights n)) [IsProbabilityMeasure μ] :
      Integrable (fun x => cos (x i)) μ := by simpa only [one_mul] using spot_int μ 1 i
  simp only [one_field,he,chargeLoss,one_ne_zero,ite_false,
    integral_sub (integrable_const _) (hi _),integral_const,probReal_univ,one_smul,
    sub_le_sub_iff_left] at hp
  rw [spot,spot,integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hp ha

lemma rough_free (p : Site n) (hd : 0 < d) (hh : 0 < h)
    (ht : 0 < t) (ha : 0 ≤ a) (hb : a ≤ b) (hb' : b ≤ 4*a)
    (hl : ∀ s : ℝ,0 < s → Quiet (box n d a s .N).law X) (hp : 0 ≤ X)
    (hw : Sized n d h U L) (hD : 0 ≤ D) (hc : Stamp n d a t D) :
    (∫ x,V x ∂freeLaw p d a) - (∫ x,V x ∂(box n d b t .N).law) ≤
      gross n t D h U X := by
  apply le_of_tendsto ((v_limit hd ha p).sub_const _)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds ht : Set.Iio t ∈ 𝓝 0)] with s hs hs'
  exact rough_step hd hh (show 0 < s from hs) (le_of_lt hs') ha hb hb' (hl s hs) hp hw hD hc

lemma contact_cap (p : Site n) (hd : 0 < d) (hh : 0 < h)
    (ht : 0 < t) (ha : 0 ≤ a) (hy : 1 < y) (hy' : y ≤ 4)
    (hl : ∀ s : ℝ,0 < s → Quiet (box n d a s .N).law X) (hp : 0 ≤ X)
    (hw : Sized n d h U L) (hD : 0 ≤ D) (hc : Stamp n d a t D)
    (hθ : (∫ x,1-cos (averageH x) ∂freeLaw p d a) ≤ X/(n:ℝ)^2)
    (hi : (∫ x,a * ∑ i,cos (x i) ∂freeLaw p d (y*a)) -
      (∫ x,a * ∑ i,cos (x i) ∂freeLaw p d a) ≤ I) :
    spotTotal (box n d a t .N).law a - spotTotal (freeLaw p d a) a ≤
      priceCap n t X y I (gross n t D h U X) := by
  have := freeLaw_prob p hd a
  have := (box n d a t .N).prob (tuned_ground hd ht (fun _ => a))
  have hv := rough_free p hd hh ht ha (le_mul_of_one_le_left ha hy.le)
    (mul_le_mul_of_nonneg_right hy' ha) hl hp hw hD hc
  rw [spotTotal_eq,spotTotal_eq,priceCap]
  apply (price p hd ha ht hy).trans
  apply add_le_add _ hi
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hy.le)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add hv (mul_le_mul_of_nonneg_left hθ (by positivity))) (by positivity))

lemma fine_free (p : Site n) (hd : 0 < d) (hh : 0 < h)
    (ht : 0 < t) (ha : 0 ≤ a)
    (hl : ∀ s : ℝ,0 < s → Quiet (box n d a s .N).law X) (hp : 0 ≤ X)
    (hw : Sized n d h U L) (hD : 0 ≤ D) (hc : Stamp n d a t D)
    (hT : 0 < T) (ht' : T ≤ 1) (htd : T*L*D ≤ 1/2) (he : 0 < η) (he' : η ≤ T)
    (hR : spotTotal (box n d a t .N).law a - spotTotal (freeLaw p d a) a ≤ R) :
    (∫ x,V x ∂freeLaw p d a) - (∫ x,V x ∂(box n d a t .N).law) ≤
      sharp n t D h U L X η T R := by
  apply le_of_tendsto ((v_limit hd ha p).sub_const _)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds ht : Set.Iio t ∈ 𝓝 0)] with s hs hs'
  exact fine_step hd hh (show 0<s from hs) (le_of_lt hs') ha (hl s hs) hp hw hD hc
    hT ht' htd he he' ((sub_le_sub_left (contact_floor p hd hs ha) _).trans hR)

end Debye.Mass
