import DBPinFibre

/-!
Exact pin order by finite-dimensional Fubini. Sites in I are integrated;
those not released remain at the specified real displacement. The
zero-mass case is covered whenever one retains a pin in each component.
-/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J S : Finset ι} {B : RealBox ι}

omit [Fintype ι] in
lemma release (hd : Disjoint I J) {f : (ι → ℝ) → ℝ} {y : ι → ℝ}
    (hi : Integrable (fun u => f (y + put (I ∪ J) u))) :
    Integrable (fun v => ∫ u, f (y + put J v + put I u)) ∧
    (∫ v, ∫ u, f (y + put J v + put I u)) = ∫ w, f (y + put (I ∪ J) w) := by
  let e := MeasurableEquiv.piFinsetUnion (fun _ => ℝ) hd
  let F := fun u => f (y + put (I ∪ J) u)
  have he : MeasurePreserving e := volume_preserving_piFinsetUnion (fun _ => ℝ) hd
  have hu := (he.integrable_comp_emb e.measurableEmbedding).mpr hi
  have h : F ∘ e = fun z : (I → ℝ) × (J → ℝ) => f (y + put J z.2 + put I z.1) := by
    ext ⟨u,v⟩
    simp only [Function.comp_apply,F,e,put_union hd,add_assoc,add_comm (put I u) (put J v)]
  change Integrable (F ∘ e) _ at hu
  refine ⟨?_,?_⟩
  · rw [h] at hu
    exact hu.integral_prod_right
  have hj := (integral_prod_symm _ hu).symm.trans (he.integral_comp' F)
  rw [h] at hj
  exact hj

lemma Admits.release (h : Admits B (I ∪ J)) (ha : ∀ i, 0 ≤ B.activity i)
    (hd : Disjoint I J) (y : ι → ℝ) :
    Integrable (fun v => fibre B I (y + put J v)) ∧
    (∫ v, fibre B I (y + put J v)) = fibre B (I ∪ J) y :=
  Pins.release hd (h.weight_int ha y)

lemma Admits.release_zero (h : Admits B (I ∪ J)) (ha : ∀ i, 0 ≤ B.activity i)
    (hd : Disjoint I J) :
    Integrable (fun v => fibre B I (put J v)) ∧
    (∫ v, fibre B I (put J v)) = fibre B (I ∪ J) 0 := by
  simpa only [zero_add] using h.release ha hd 0

lemma aligned_fibre (B : RealBox ι) (ha : ∀ i, 0 ≤ B.activity i)
    (I : Finset ι) (y : ι → ℝ) :
    (B.aligned ha).mass (put I).toAddMonoidHom y 0 volume = fibre B I y := by
  change (∫ u,(B.aligned ha).weight 0 (y+put I u)) = _
  rw [B.aligned_weight ha]
  rfl

lemma Admits.pin_ratio (h : Admits B (I ∪ J)) (ha : ∀ i, 0 ≤ B.activity i)
    (hd : Disjoint I J) (y : ι → ℝ) :
    fibre B I y * fibre B (I ∪ J) 0 ≤ fibre B (I ∪ J) y * fibre B I 0 := by
  have hc := h.mono (subset_union_left (s₁:=I) (s₂:=J))
  have H := (B.aligned ha).pin (put I).toAddMonoidHom y 0 volume
    (put J).toAddMonoidHom (replica_real I)
    (put I).continuous_of_finiteDimensional.measurable (hc.integrable ha)
    (by simpa only [aligned_fibre,LinearMap.toAddMonoidHom_coe] using (h.release ha hd y).1)
    (by simpa only [aligned_fibre,LinearMap.toAddMonoidHom_coe] using (h.release_zero ha hd).1)
  simp only [aligned_fibre,LinearMap.toAddMonoidHom_coe] at H
  rw [← (h.release_zero ha hd).2,← (h.release ha hd y).2]
  exact H

theorem Admits.pair_order (h : Admits B (I ∪ J ∪ S)) (ha : ∀ i, 0 ≤ B.activity i)
    (hij : Disjoint I J) (hs : Disjoint (I ∪ J) S) :
    fibre B (I ∪ S) 0 * fibre B (I ∪ J) 0 ≤
      fibre B (I ∪ J ∪ S) 0 * fibre B I 0 := by
  have h₁ : Admits B (I ∪ J) := h.mono subset_union_left
  have h₂ : Admits B (I ∪ S) := h.mono (union_subset_union subset_union_left (Subset.refl _))
  have hu := h.release_zero ha hs
  have hv := h₂.release_zero ha (disjoint_of_subset_left subset_union_left hs)
  rw [← hu.2,←hv.2,← integral_mul_const,← integral_mul_const]
  exact integral_mono (hv.1.mul_const _) (hu.1.mul_const _)
    (fun v => h₁.pin_ratio ha hij (put S v))

end Debye.Pins
