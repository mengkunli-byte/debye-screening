import DBFinite
import DBExtension

/-! Transfer of real-cylinder statements through arbitrary filters.
In particular the thermodynamic limit is not restricted to one sequence. -/
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Debye

def RealLimit {α : Type} (l : Filter α) (ν : α → Law) (μ : Law) : Prop :=
  ∀ (I : Type) [Finite I] (p : I → Test) (g : (I → ℝ) → ℝ),
    Continuous g → (∃ C, ∀ u, |g u| ≤ C) →
    Tendsto (fun i => ∫ a, g (fun j => a.1 (p j)) ∂ν i) l
      (𝓝 (∫ a, g (fun j => a.1 (p j)) ∂μ))

variable {α : Type} {l : Filter α} {ν : α → Law} {μ : Law}

theorem Joint.realLimit {v : Square → Law} (h : Joint .D v μ) :
    RealLimit Square.exhaust v μ := by
  intro I hI p g hg hb
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFin I
  have hc : Continuous (fun a : (Fin (Fintype.card I) → ℝ) × (Fin 0 → ℂ) =>
      g (fun j => a.1 (e j))) :=
    hg.comp (continuous_pi fun i => (continuous_apply _).comp continuous_fst)
  obtain ⟨C,hC⟩ := hb
  have H := h _ 0 (p ∘ e.symm) Fin.elim0 (Or.inl rfl) _ hc ⟨C,fun a => hC _⟩
  simpa only [Function.comp_apply,finiteView,Equiv.symm_apply_apply] using H

theorem RealLimit.precomp (h : RealLimit l ν μ) {β : Type} {k : Filter β} {s : β → α}
    (hs : Tendsto s k l) : RealLimit k (ν ∘ s) μ :=
  fun I _ p g hg hb => (h I p g hg hb).comp hs

theorem RealLimit.complex [∀ x, IsProbabilityMeasure (ν x)] [IsProbabilityMeasure μ]
    (h : RealLimit l ν μ) (I : Type) [Finite I] (p : I → Test) (g : (I → ℝ) → ℂ)
    (hg : Continuous g) (hb : ∃ C, ∀ u, ‖g u‖ ≤ C) :
    Tendsto (fun i => ∫ a, g (fun j => a.1 (p j)) ∂ν i) l
      (𝓝 (∫ a, g (fun j => a.1 (p j)) ∂μ)) := by
  let _ := Fintype.ofFinite I
  obtain ⟨C,hC⟩ := hb
  have hi (τ : Law) [IsProbabilityMeasure τ] :
      Integrable (fun a : Sample => g (fun j => a.1 (p j))) τ := by
    refine (integrable_const C).mono' ?_ (ae_of_all _ fun a => hC _)
    exact (hg.measurable.comp (Measurable.of_eval fun i => measurable_eval (p i))).aestronglyMeasurable
  have hre := h I p (fun x => (g x).re) (Complex.continuous_re.comp hg)
    ⟨C,fun x => (Complex.abs_re_le_norm _).trans (hC x)⟩
  have him := h I p (fun x => (g x).im) (Complex.continuous_im.comp hg)
    ⟨C,fun x => (Complex.abs_im_le_norm _).trans (hC x)⟩
  have hz (τ : Law) [IsProbabilityMeasure τ] :
      (∫ a, g (fun j => a.1 (p j)) ∂τ) =
      ((∫ a, (g (fun j => a.1 (p j))).re ∂τ : ℝ) : ℂ) +
      ((∫ a, (g (fun j => a.1 (p j))).im ∂τ : ℝ) : ℂ) * Complex.I := by
    exact (Complex.ext
      (by simpa using (integral_re (hi τ)).symm)
      (by simpa using (integral_im (hi τ)).symm))
  simp_rw [hz]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul tendsto_const_nhds)

theorem RealLimit.bracket [∀ x, IsProbabilityMeasure (ν x)] [IsProbabilityMeasure μ]
    (h : RealLimit l ν μ) {F G : OS.Functional} (hf : OS.Cylinder F)
    (hg : OS.Cylinder G) : Tendsto (fun i => OS.bracket (ν i) F G) l (𝓝 (OS.bracket μ F G)) := by
  obtain ⟨I,hI,p,f,_,hc,⟨A,hA⟩,ef⟩ := hf
  obtain ⟨J,hJ,q,g,_,hd,⟨B,hB⟩,eg⟩ := hg
  let u := Sum.elim (OS.flipTest ∘ p) q
  let H := fun x : I ⊕ J → ℝ => conj (f (x ∘ Sum.inl)) * g (x ∘ Sum.inr)
  have hc' : Continuous H :=
    (Complex.continuous_conj.comp (hc.comp (continuous_pi fun i => continuous_apply _))).mul
      (hd.comp (continuous_pi fun i => continuous_apply _))
  have hb : ∀ x, ‖H x‖ ≤ A*B := by
    intro x
    unfold H
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA 0))
  simp only [OS.bracket, ef, eg]
  exact h.complex _ u H hc' ⟨A*B,hb⟩

theorem RealLimit.RP [l.NeBot] [∀ x, IsProbabilityMeasure (ν x)] [IsProbabilityMeasure μ]
    (h : RealLimit l ν μ) (hp : ∀ᶠ i in l, OS.RP (ν i)) : OS.RP μ := by
  intro F hF
  have hb := h.bracket hF hF
  exact ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hb)
      (hp.mono fun i hi => (hi F hF).1),
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hb)
      (tendsto_const_nhds.congr' (hp.mono fun i hi => (hi F hF).2.symm))⟩

end Debye
