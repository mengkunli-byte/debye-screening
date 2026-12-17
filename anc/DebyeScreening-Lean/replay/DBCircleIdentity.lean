import DBCircleStep
import DBJointUnique

/-! All finite-circle determining polynomials have the same expectation
in any two realizations of the same variational Gaussian experiment.
No integrability estimates uniform in the cutoff are used here. -/

open MeasureTheory Filter Topology
noncomputable section
namespace Debye

theorem law_eq_of_mixed {μ ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasVertexExp μ) (hν : HasVertexExp ν)
    (h : ∀ {n k : ℕ} (c : Fin n → ℝ) (f : Fin n → Test) (s : Fin k → Bool) (w : Fin k → Weight),
      Grid.charMixed μ c f s w = Grid.charMixed ν c f s w) : μ = ν := by
  have hm : MixedLimit (⊤ : Filter Unit) (fun _ => μ) ν .D := by
    intro n k c f s w _
    rw [← h c f s w]
    exact tendsto_const_nhds
  have hu : JointAlong (⊤ : Filter Unit) (fun _ => μ) μ .D :=
    fun _ _ _ _ _ _ _ _ => tendsto_const_nhds
  exact hu.unique (hm.joint (fun _ => hμ) hν ((hasVertexExp_const _).mpr hμ))

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} {b : Wall} {q : Square}
  {d ε : ℝ} {X : Ω → Probe → ℝ} {Y : Ξ → Probe → ℝ}
  {V : Ω → Weight → ℂ} {W : Ξ → Weight → ℂ}

theorem GaussianBox.source_match (hg : GaussianBox b q d μ X) (hf : GaussianBox b q d ν Y)
    (he : 0 < ε) {k n : ℕ} (p : Fin n → Probe) (c : Fin n → ℝ)
    (s : Fin k → Bool) (w : Fin k → Weight) :
    (∫ a, circleSource q d ε p c s w (X a) ∂μ) =
      ∫ a, circleSource q d ε p c s w (Y a) ∂ν := by
  induction k generalizing n with
  | zero =>
    obtain ⟨v,hv,h₁⟩ := hg.2.2.2 n p c
    obtain ⟨u,hu,h₂⟩ := hf.2.2.2 n p c
    rw [hu.unique hv] at h₂
    simpa [circleSource,vertexProd] using h₁.trans h₂.symm
  | succ k ih =>
    rw [hg.circle_step he p c s w,hf.circle_step he p c s w]
    exact congrArg (fun z : ℂ => ε ^ (-d) • z) (integral_congr_ae
      (ae_of_all _ fun y => congrArg (fun z => signed (w 0 y) (s 0) * z)
        (ih (Fin.cons (Probe.circle y ε) p) (Fin.cons (Grid.charge (s 0)) c)
          (Fin.tail s) (Fin.tail w))))

theorem GaussianBox.cut_unique (hg : GaussianBox b q d μ X) (hf : GaussianBox b q d ν Y)
    (he : 0 < ε) : cutLaw q d ε μ X = cutLaw q d ε ν Y := by
  have := hg.cut_prob he
  have := hf.cut_prob he
  refine law_eq_of_mixed (hg.cut_exp he) (hf.cut_exp he) ?_
  intro n k c f s w
  rw [Grid.charMixed, Grid.charMixed,cutLaw,cutLaw,
    integral_map (hg.cut_meas he).aemeasurable (Grid.measurable_probeMix c f s w).aestronglyMeasurable,
    integral_map (hf.cut_meas he).aemeasurable (Grid.measurable_probeMix c f s w).aestronglyMeasurable]
  exact hg.source_match hf he (Probe.test ∘ f) c s w

theorem GaussianBox.raw_unique (hg : GaussianBox b q d μ X) (hv : VertexLimit q d μ X V)
    (hf : GaussianBox b q d ν Y) (hw : VertexLimit q d ν Y W) :
    μ.map (rawSample X V) = ν.map (rawSample Y W) := by
  have := hg.raw_prob hv
  have := hf.raw_prob hw
  refine (hg.joint_cut hv).unique ?_
  intro n k f w hp G hG hB
  refine Tendsto.congr' ?_ (hf.joint_cut hw n k f w hp G hG hB)
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [hg.cut_unique hf (show 0 < ε from he)]

end Debye
