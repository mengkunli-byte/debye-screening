import DBGaussianBox
import DBPlasmaPlane
import DBUvVolume

/-! Exponential activation and the choice of all vessels at once.
The remaining premise here is the L² UV limit, not a postulate that
a vessel with specified interacting observables exists. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye

lemma GaussianBox.activate {d : ℝ} {b : Wall} {q : Square}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Probe → ℝ} {V : Ω → Weight → ℂ}
    (hg : GaussianBox b q d μ X) (hv : VertexLimit q d μ X V)
    (hd : 0 < d) (hd1 : d < 1) (z : ℝ) :
    ∃ ν Z, FiniteLaw d z b q ν Z := by
  have := hg.1
  have h0 : logTilt q 0 V = 0 := by ext; simp [logTilt]
  have hf : FiniteLaw d 0 b q (μ.map (rawSample X V)) 1 :=
    ⟨Ω,inferInstance,μ,X,V,hg,hv,by simp [h0],by simp [h0],by rw [h0,tilted_zero]⟩
  exact ⟨_,_,hf.activate (hg.raw_exp hv hd hd1) z⟩

theorem finite_of_vertex {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hv : ∀ (b : Wall) (q : Square) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (X : Ω → Probe → ℝ), GaussianBox b q d μ X → ∃ V, VertexLimit q d μ X V)
    (z : ℝ) : ∃ ν Z, finiteFamily d z ν Z := by
  have ht (b : Wall) (q : Square) : ∃ ν Z, FiniteLaw d z b q ν Z := by
    obtain ⟨Ω,m,μ,X,hg⟩ := gaussianBox_exists b q hd
    obtain ⟨V,hV⟩ := hv b q Ω μ X hg
    exact hg.activate hV hd hd1 z
  choose ν Z h using ht
  exact ⟨ν,Z,h⟩

end Debye

#print axioms Debye.finite_of_vertex
