import DBCircleIdentity

/-!
# Independence of the finite-volume realization

Existence of a scaling limit is not an input to any uniqueness theorem
below. The only hypotheses are the original finite-volume definitions.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye
variable {d z Z Z' : ℝ} {b : Wall} {q : Square} {ν ν' : Law}

lemma FiniteLaw.raw (h : FiniteLaw d z b q ν Z) :
    ∃ ρ : Law, FiniteLaw d 0 b q ρ 1 ∧
      Integrable (fun a => Real.exp (perturbVertex z q.window a)) ρ ∧
      Z = (∫ a, Real.exp (perturbVertex z q.window a) ∂ρ) ∧
      ν = ρ.tilted (perturbVertex z q.window) := by
  obtain ⟨Ω,m,μ,X,V,hg,hv,hi,rfl,rfl⟩ := h
  have hm := raw_meas hg hv
  have ht := perturbVertex_meas z q.window
  have := hg.1
  refine ⟨μ.map (rawSample X V),?_,?_,?_,?_⟩
  · have h0 : logTilt q 0 V = 0 := by ext; simp [logTilt]
    exact ⟨Ω,m,μ,X,V,hg,hv,by simp [h0],by simp [h0],by rw [h0,tilted_zero]⟩
  · rw [integrable_map_measure ht.exp.aestronglyMeasurable hm.aemeasurable]
    exact hi
  · rw [integral_map hm.aemeasurable ht.exp.aestronglyMeasurable]; rfl
  · exact (tilted_map_eq μ hm ht).symm

theorem FiniteLaw.unique (h : FiniteLaw d z b q ν Z) (h' : FiniteLaw d z b q ν' Z') :
    ν = ν' ∧ Z = Z' := by
  obtain ⟨Ω,m,μ,X,V,hg,hv,_,rfl,rfl⟩ := h
  obtain ⟨Ξ,n,ρ,Y,W,hf,hw,_,rfl,rfl⟩ := h'
  have e := hg.raw_unique hv hf hw
  have ht := perturbVertex_meas z q.window
  constructor
  · exact (tilted_map_eq μ (raw_meas hg hv) ht).symm.trans
      ((congrArg (fun u : Law => u.tilted (perturbVertex z q.window)) e).trans
        (tilted_map_eq ρ (raw_meas hf hw) ht))
  · have et := congrArg (fun u : Law => ∫ a, Real.exp (perturbVertex z q.window a) ∂u) e
    change (∫ a, Real.exp (perturbVertex z q.window a) ∂μ.map (rawSample X V)) =
      (∫ a, Real.exp (perturbVertex z q.window a) ∂ρ.map (rawSample Y W)) at et
    rw [integral_map (raw_meas hg hv).aemeasurable ht.exp.aestronglyMeasurable,
      integral_map (raw_meas hf hw).aemeasurable ht.exp.aestronglyMeasurable] at et
    exact et

theorem finiteFamily.unique {ν ν' : Family} {Z Z' : Partitions}
    (h : finiteFamily d z ν Z) (h' : finiteFamily d z ν' Z') : ν = ν' ∧ Z = Z' :=
  ⟨funext fun b => funext fun q => ((h b q).unique (h' b q)).1,
   funext fun b => funext fun q => ((h b q).unique (h' b q)).2⟩

/-- The actual quantified proposition is equivalent to constructing
one such finite-family witness, proving *every* conclusion for it. -/
theorem all_realizations (d z c : ℝ) (ν : Family) (Z : Partitions)
    (h : finiteFamily d z ν Z) (μ : Law) (hm : Bulk μ c)
    (hi : identification d z ν Z) (hj : ∀ b, Joint b (ν b) μ ∧ VertexMoments (ν b) μ) :
    (∃ (τ : Family) (P : Partitions), finiteFamily d z τ P) ∧
    ∃ m : Law, Bulk m c ∧ ∀ (τ : Family) (P : Partitions),
      finiteFamily d z τ P → identification d z τ P ∧ ∀ b,
        Joint b (τ b) m ∧ VertexMoments (τ b) m := by
  refine ⟨⟨ν,Z,h⟩,μ,hm,fun τ P ht => ?_⟩
  obtain ⟨rfl,rfl⟩ := h.unique ht
  exact ⟨hi,hj⟩

end Debye
#print axioms Debye.FiniteLaw.unique
