import DBRatioBase
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Four-functions inequality on real finite-dimensional lattices

A direct Fubini proof, including the exceptional set of non-integrable
slices. The fibers need not be discrete, bounded, or probability spaces.
-/
open MeasureTheory Filter
noncomputable section
namespace Debye

/-- The integral four-functions inequality on μ. -/
def Four {Ω : Type*} [Lattice Ω] [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ A B C D : Ω → ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ D →
    Integrable A μ → Integrable B μ → Integrable C μ → Integrable D μ →
    (∀ x y, A x * B y ≤ C (x ⊔ y) * D (x ⊓ y)) →
    (∫ x, A x ∂μ) * (∫ x, B x ∂μ) ≤ (∫ x, C x ∂μ) * (∫ x, D x ∂μ)

private lemma square_pair {u v s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : u ≤ s) (hv : v ≤ s) (h : u * v ≤ s * t) : u + v ≤ s + t := by
  rcases hs.eq_or_lt with h₀|h₀
  · linarith
  apply le_of_mul_le_mul_left _ h₀
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv), h]

private lemma four_line_pair {A B C D : ℝ → ℝ} {x y : ℝ}
    (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C) (d : 0 ≤ D)
    (hxx : A x * B x ≤ C x * D x) (hyy : A y * B y ≤ C y * D y)
    (hxy : A x * B y ≤ C (x ⊔ y) * D (x ⊓ y))
    (hyx : A y * B x ≤ C (y ⊔ x) * D (y ⊓ x)) :
    A x * B y + B x * A y ≤ C x * D y + D x * C y := by
  have hm : (A x * B y) * (B x * A y) ≤ (C x * D y) * (D x * C y) := by
    convert mul_le_mul hxx hyy (mul_nonneg (a _) (b _)) (mul_nonneg (c _) (d _)) using 1 <;> ring
  rw [sup_comm, inf_comm, mul_comm (A y)] at hyx
  rcases le_total x y with h|h
  · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, mul_comm (C y)] at hxy hyx
    rw [add_comm (C x * D y)]
    rw [mul_comm (C x * D y)] at hm
    exact square_pair (mul_nonneg (d _) (c _)) (mul_nonneg (c _) (d _)) hxy hyx hm
  · rw [sup_eq_left.mpr h, inf_eq_right.mpr h] at hxy hyx
    exact square_pair (mul_nonneg (c _) (d _)) (mul_nonneg (d _) (c _)) hxy hyx hm

/-- Integration of a two-copy bound; later usable for Ginibre as well. -/
theorem four_of_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B C D : Ω → ℝ}
    (a : Integrable A μ) (b : Integrable B μ) (c : Integrable C μ) (d : Integrable D μ)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, A x * B y + B x * A y ≤ C x * D y + D x * C y) :
    (∫ x, A x ∂μ) * (∫ x, B x ∂μ) ≤ (∫ x, C x ∂μ) * (∫ x, D x ∂μ) := by
  have aux : ∀ᵐ x ∂μ, A x * (∫ y, B y ∂μ) + B x * (∫ y, A y ∂μ) ≤
        C x * (∫ y, D y ∂μ) + D x * (∫ y, C y ∂μ) := by
    filter_upwards [h] with x hx
    have he := integral_mono_ae ((b.const_mul (A x)).add (a.const_mul (B x)))
      ((d.const_mul (C x)).add (c.const_mul (D x))) hx
    simpa only [Pi.add_apply, integral_add (b.const_mul (A x)) (a.const_mul (B x)),
      integral_add (d.const_mul (C x)) (c.const_mul (D x)), integral_const_mul] using he
  have he := integral_mono_ae
    ((a.mul_const (∫ y, B y ∂μ)).add (b.mul_const (∫ y, A y ∂μ)))
    ((c.mul_const (∫ y, D y ∂μ)).add (d.mul_const (∫ y, C y ∂μ))) aux
  simp only [Pi.add_apply, integral_add (a.mul_const _) (b.mul_const _),
    integral_add (c.mul_const _) (d.mul_const _), integral_mul_const] at he
  linarith

theorem Four.step {Ω : Type*} [Lattice Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] (h : Four μ) (ν : Measure ℝ) [SFinite ν] :
    Four (ν.prod μ) := by
  intro A B C D ia ib ic id ha hb hc hd hs
  rw [integral_prod _ ha, integral_prod _ hb, integral_prod _ hc, integral_prod _ hd]
  apply four_of_pair ha.integral_prod_left hb.integral_prod_left
    hc.integral_prod_left hd.integral_prod_left
  let Good (x : ℝ) := Integrable (fun y => A (x,y)) μ ∧ Integrable (fun y => B (x,y)) μ ∧
    Integrable (fun y => C (x,y)) μ ∧ Integrable (fun y => D (x,y)) μ
  have hg : ∀ᵐ x ∂ν, Good x :=
    ha.prod_right_ae.and (hb.prod_right_ae.and (hc.prod_right_ae.and hd.prod_right_ae))
  have hm (x y : ℝ) (hx : Good x) (hy : Good y) :
      (∫ z, A (x,z) ∂μ) * (∫ z, B (y,z) ∂μ) ≤
      (∫ z, C (x ⊔ y,z) ∂μ) * (∫ z, D (x ⊓ y,z) ∂μ) := by
    have hp : Good (x ⊔ y) ∧ Good (x ⊓ y) := by
      rcases le_total x y with l|l
      · rwa [sup_eq_right.mpr l, inf_eq_left.mpr l, and_iff_left hx]
      · rwa [sup_eq_left.mpr l, inf_eq_right.mpr l, and_iff_left hy]
    exact h _ _ _ _ (fun z => ia (x,z)) (fun z => ib (y,z))
      (fun z => ic (x ⊔ y,z)) (fun z => id (x ⊓ y,z))
      hx.1 hy.2.1 hp.1.2.2.1 hp.2.2.2.2 (fun z w => hs (x,z) (y,w))
  filter_upwards [hg] with x hx
  filter_upwards [hg] with y hy
  exact four_line_pair (fun x => integral_nonneg (fun z => ia (x,z)))
    (fun x => integral_nonneg (fun z => ib (x,z))) (fun x => integral_nonneg (fun z => ic (x,z)))
    (fun x => integral_nonneg (fun z => id (x,z))) (by simpa using hm x x hx hx)
    (by simpa using hm y y hy hy) (hm x y hx hy) (hm y x hy hx)

theorem Four.reindex {Ω Γ : Type*} [Lattice Ω] [Lattice Γ] [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} {ν : Measure Γ} (h : Four μ) (e : Ω ≃ᵐ Γ)
    (hp : MeasurePreserving e μ ν) (hs : ∀ x y, e (x ⊔ y) = e x ⊔ e y)
    (hi : ∀ x y, e (x ⊓ y) = e x ⊓ e y) : Four ν := by
  intro A B C D ia ib ic id ha hb hc hd hg
  rw [← hp.integral_comp' A, ← hp.integral_comp' B, ← hp.integral_comp' C, ← hp.integral_comp' D]
  exact h (A ∘ e) (B ∘ e) (C ∘ e) (D ∘ e) (fun x => ia _) (fun x => ib _)
    (fun x => ic _) (fun x => id _) ((hp.integrable_comp_emb e.measurableEmbedding).mpr ha)
    ((hp.integrable_comp_emb e.measurableEmbedding).mpr hb)
    ((hp.integrable_comp_emb e.measurableEmbedding).mpr hc)
    ((hp.integrable_comp_emb e.measurableEmbedding).mpr hd)
    (fun x y => by simpa only [Function.comp_apply, hs, hi] using hg (e x) (e y))

theorem four_fin (n : ℕ) : Four (volume : Measure (Fin n → ℝ)) := by
  induction n with
  | zero =>
    intro A B C D _ _ _ _ _ _ _ _ hg
    rw [integral_unique, integral_unique, integral_unique, integral_unique]
    simp only [smul_eq_mul]
    have h := hg (@default _ Unique.instInhabited) (@default _ Unique.instInhabited)
    rw [sup_idem, inf_idem] at h
    convert mul_le_mul_of_nonneg_left h (sq_nonneg ((volume : Measure (Fin 0 → ℝ)).real Set.univ))
      using 1 <;> ring
  | succ n ih =>
    apply (ih.step volume).reindex _ (volume_preserving_piFinSuccAbove
      (fun _ : Fin (n+1) => ℝ) 0).symm
    all_goals
      intro x y
      ext i
      cases i using Fin.cases <;>
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem four_real (ι : Type*) [Fintype ι] : Four (volume : Measure (ι → ℝ)) := by
  apply (four_fin (Fintype.card ι)).reindex _
    (volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) (Fintype.equivFin ι).symm)
  all_goals
    intro x y
    ext i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']

end Debye

