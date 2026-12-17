import DBPinExpect
import DBRatioLift

/-! A first absolute insertion above the exterior: no ground is
assumed for the unpinned law. The likelihood pays for the missing
constant mode, so it is essential to integrate the product. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J X : Finset ι} {B : RealBox ι}

lemma release_back (hd : Disjoint I J) {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (ha : ∀ v, Integrable (fun u => f (put J v + put I u)))
    (hb : Integrable (fun v => ∫ u, f (put J v + put I u))) :
    (∫ w, f (put (I ∪ J) w)) = ∫ v, ∫ u, f (put J v + put I u) := by
  let e := MeasurableEquiv.piFinsetUnion (fun _ => ℝ) hd
  let F := fun u => f (put (I ∪ J) u)
  have he : MeasurePreserving e := volume_preserving_piFinsetUnion (fun _ => ℝ) hd
  have h : F ∘ e = fun z : (I → ℝ) × (J → ℝ) => f (put J z.2 + put I z.1) := by
    ext ⟨u,v⟩
    simp only [Function.comp_apply,F,e,put_union hd,add_comm (put I u) (put J v)]
  change (∫ w,F w) = _
  rw [←he.integral_comp' F]
  change (∫ z,(F ∘ e) z ∂(volume.prod volume)) = _
  rw [h]
  apply integral_prod_symm
  have hm := hf.comp (((put J).continuous_of_finiteDimensional.comp
    (continuous_snd (X:=I → ℝ))).add
    ((put I).continuous_of_finiteDimensional.comp continuous_fst)).measurable
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ ha,?_⟩
  simpa only [Function.comp_apply,Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (hp _)] using hb

theorem Admits.offer_integral (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i)
    (hx : X ⊆ I) (hs : Admits B Xᶜ) :
    Integrable (fun x => offer B I X x * B.weight x) ∧
    (∫ x, offer B I X x * B.weight x) = fibre B Xᶜ 0 := by
  let f := fun x => offer B I X x * B.weight x
  have hd : Disjoint I Iᶜ := disjoint_compl_right
  have he : I \ X ∪ Iᶜ = Xᶜ := by
    ext i
    have hh : i ∈ X → i ∈ I := fun h => hx h
    simp only [mem_union,mem_sdiff,mem_compl]
    tauto
  have hs' : Admits B (I \ X ∪ Iᶜ) := he.symm ▸ hs
  have hrel := hs'.release_zero ha (hd.mono_left sdiff_subset)
  have hh (v : ↥Iᶜ → ℝ) (u : I → ℝ) : offer B I X (put Iᶜ v + put I u) =
      fibre B (I \ X) (put Iᶜ v) / fibre B I (put Iᶜ v) := by
    rw [offer,wipe_put,put_fixed hd]
  have hi (v : ↥Iᶜ → ℝ) : (∫ u,f (put Iᶜ v + put I u)) =
      fibre B (I \ X) (put Iᶜ v) := by
    simp only [f,hh,integral_const_mul]
    exact div_mul_cancel₀ _ (h.pos ha _).ne'
  have hfi : (∫ x,f x) = fibre B Xᶜ 0 := by
    rw [←released,←show I ∪ Iᶜ = univ from by ext i; simp]
    rw [release_back (f:=f) hd ((borel_offer B I X).mul B.weight_cont.measurable) (fun x =>
      mul_nonneg (h.offer_bounds ha hx x).1.le (B.weight_nonneg x)) _ _]
    · simp only [hi,hrel.2,he]
    · intro v
      simp only [f,hh]
      exact (h.weight_int ha _).const_mul _
    · simp only [hi]
      exact hrel.1
  refine ⟨?_,hfi⟩
  by_contra hn
  exact (hs.pos ha 0).ne' (hfi.symm.trans (integral_undef hn))

end Debye.Pins
