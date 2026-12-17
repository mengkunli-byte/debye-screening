import DBStatement

/-! # Normalization checks for the continuum definition -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye

variable {d z Z : ℝ} {b : Wall} {q : Square} {ν : Law}

lemma measurable_eval (f : Test) : Measurable (RealField f) :=
  (measurable_pi_apply f).comp measurable_fst

lemma measurable_vertex (w : Weight) (s : Bool) : Measurable (Vertex w s) := by
  have h : Measurable (fun a : Sample => a.2 w) :=
    (measurable_pi_apply w).comp measurable_snd
  cases s
  · exact (show Continuous (fun y : ℂ => star y) from continuous_star).measurable.comp h
  · exact h

lemma measurable_vertexProd {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight) :
    Measurable (vertexProd s w) :=
  Finset.measurable_prod _ fun i _ => measurable_vertex (w i) (s i)

lemma measurable_view {n m : ℕ} (f : Fin n → Test) (w : Fin m → Weight) :
    Measurable (finiteView f w) := by
  exact (Measurable.of_eval (fun i => measurable_eval (f i))).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply (w i)).comp measurable_snd)

lemma FiniteLaw.normalized (h : FiniteLaw d z b q ν Z) :
    0 < Z ∧ IsProbabilityMeasure ν := by
  obtain ⟨Ω,m,μ,X,V,hX,hV,hint,rfl,rfl⟩ := h
  have hp : IsProbabilityMeasure μ := hX.1
  have ht := isProbabilityMeasure_tilted hint
  have mX : Measurable (fun a f => X a (.test f)) :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp hX.2.1
  have hm : Measurable (rawSample X V) := mX.prodMk hV.1
  refine ⟨integral_exp_pos hint,⟨?_⟩⟩
  rw [Measure.map_apply hm MeasurableSet.univ]
  simp

theorem rate_pos (hd : 0 < z) (h : 0 < d) (c : ℝ) : 0 < rate c z d :=
  mul_pos h (Real.rpow_pos_of_pos hd _)

theorem finiteFamily.probability {ν : Family} {Z : Partitions}
    (h : finiteFamily d z ν Z) (b q) : IsProbabilityMeasure (ν b q) :=
  (h b q).normalized.2

end Debye
