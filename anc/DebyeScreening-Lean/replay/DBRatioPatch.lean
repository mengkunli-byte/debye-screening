import DBRatioNewman

/-! Genuine conditional patch averages under the finite Gibbs density.
The exterior test identity is obtained by Fubini, not posited as a
conditional independence hypothesis. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox

variable {ι : Type} [Fintype ι] (B : RealBox ι) (I : ι → Prop)

abbrev InPatch := (Subtype I → ℝ)
abbrev Exterior := ({i // ¬ I i} → ℝ)

def cut : (ι → ℝ) ≃ᵐ (InPatch I × Exterior I) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) I

def join (u : InPatch I) (z : Exterior I) := (cut I).symm (u,z)

omit [Fintype ι] in
lemma join_at (u : InPatch I) (z : Exterior I) (i : ι) :
    join I u z i = if h : I i then u ⟨i,h⟩ else z ⟨i,h⟩ :=
  Equiv.piEquivPiSubtypeProd_symm_apply I (fun _ => ℝ) (u,z) i

omit [Fintype ι] in
lemma join_cont (z : Exterior I) : Continuous (fun u => join I u z) := by
  apply continuous_pi
  intro i
  simp only [join_at]
  split <;> fun_prop

lemma join_sq (u : InPatch I) (z : Exterior I) :
    sqnorm (join I u z) = sqnorm u + sqnorm z := by
  unfold sqnorm
  rw [← Fintype.sum_subtype_add_sum_subtype I (fun i => (join I u z i)^2)]
  congr 1
  · exact sum_congr rfl fun i _ => by simp only [join_at, i.property, ↓reduceDIte]
  · exact sum_congr rfl fun i _ => by simp only [join_at, i.property, ↓reduceDIte]

def slice (z : Exterior I) (u : InPatch I) := B.weight (join I u z)

theorem slice_int (h : B.Grounded) (z : Exterior I) : Integrable (B.slice I z) := by
  obtain ⟨c,hc,hd⟩ := B.dominated_weight h
  apply ((integrable_radial (ι := Subtype I) hc).const_mul (Real.exp B.budget)).mono'
    (B.weight_cont.comp (join_cont I z)).aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs, Function.comp_apply, abs_of_pos (B.weight_pos _)]
  refine (hd _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
  rw [join_sq]
  linarith only [mul_nonneg hc.le (sqnorm_nonneg z)]

theorem slice_pos (h : B.Grounded) (z : Exterior I) : 0 < ∫ u, B.slice I z u := by
  have hp (u : InPatch I) : 0 < B.slice I z u := B.weight_pos _
  apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) (B.slice_int I h z)).mpr
  rw [show Function.support (B.slice I z) = Set.univ from
    Set.eq_univ_of_forall fun x => (hp x).ne']
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

def patchMean (f : (ι → ℝ) → ℝ) (z : Exterior I) : ℝ :=
  (∫ u, B.slice I z u * f (join I u z)) / ∫ u, B.slice I z u

def patch (f : (ι → ℝ) → ℝ) (x : ι → ℝ) := B.patchMean I f ((cut I x).2)

def outside (g : (ι → ℝ) → ℝ) : Prop :=
  ∀ u z, g (join I u z) = g (join I 0 z)

theorem patch_join (f : (ι → ℝ) → ℝ) (u : InPatch I) (z : Exterior I) :
    B.patch I f (join I u z) = B.patchMean I f z := by
  simp [patch,join]

theorem law_weight_int {f : (ι → ℝ) → ℝ} (h : B.Grounded) (hf : Integrable f B.law) :
    Integrable (fun x => B.weight x * f x) := by
  have hp : 0 ≤ fun x => B.weight x / B.Z :=
    fun _ => div_nonneg (B.weight_pos _).le (B.Z_pos h).le
  have ht := ((densityLaw_int hp (B.weight_cont.aemeasurable.div_const B.Z) f).mp hf).mul_const B.Z
  simpa only [div_mul_eq_mul_div, div_mul_cancel₀ _ (B.Z_pos h).ne'] using ht

lemma split_integral (f : (ι → ℝ) → ℝ) (hf : Integrable f) :
    (∫ x, f x) = ∫ z, ∫ u, f (join I u z) := by
  have ht : MeasurePreserving (cut I).symm :=
    MeasurePreserving.symm (cut I) (volume_preserving_piEquivPiSubtypeProd (fun _ => ℝ) I)
  have hi := (ht.integrable_comp_emb (cut I).symm.measurableEmbedding).mpr hf
  exact (ht.integral_comp' f).symm.trans (integral_prod_symm _ hi)

theorem patch_rule (h : B.Grounded) {f g : (ι → ℝ) → ℝ}
    (hf : Integrable (f*g) B.law) (hg : Integrable (B.patch I f*g) B.law)
    (ho : outside I g) :
    (∫ x, f x * g x ∂B.law) = ∫ x, B.patch I f x * g x ∂B.law := by
  rw [B.eval,B.eval]
  have h1 : Integrable (fun x => B.weight x * (f x * g x)) := B.law_weight_int h hf
  have h2 : Integrable (fun x => B.weight x * (B.patch I f x * g x)) := B.law_weight_int h hg
  rw [split_integral I _ h1, split_integral I _ h2]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  unfold outside at ho
  simp only [ho, B.patch_join]
  simp only [← mul_assoc, integral_mul_const]
  rw [patchMean]
  change _ = ((∫ u, B.slice I z u) * (_ / ∫ u, B.slice I z u)) * _
  rw [mul_div_cancel₀ _ (B.slice_pos I h z).ne']
  rfl

end Debye.RealBox
