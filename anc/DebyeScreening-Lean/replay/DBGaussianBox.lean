import DBRepresent
import DBRawWhite

/-! # Actual existence of all three continuum Gaussian experiments

This theorem constructs the law before the vertex limits and interaction.
Its hypotheses are exactly the square, wall, and strict positivity of d.
In particular no boundedness, positivity, or regularity of an unspecified
Green kernel is postulated. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye
open Energy

theorem gaussianBox_exists (b : Wall) (q : Square) {d : ℝ} (hd : 0 < d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : Ω → Probe → ℝ),
      GaussianBox b q d μ X := by
  let E := H (energyRegion b q)
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have : SecondCountableTopology E := second (energyRegion b q)
  choose v hv using Energy.represent b q hd
  obtain ⟨μ,hμ,hw⟩ := Iso.white_exists E
  obtain ⟨F,hF,hmod⟩ := hw.joint
  refine ⟨(E → ℝ) × ℝ,inferInstance,μ.prod Grid.angleLaw,Iso.reading b q v F,
    inferInstance,?_,?_,?_⟩
  · refine Measurable.of_eval fun p => ?_
    exact (hF.comp (measurable_fst.prodMk (measurable_const (a:=v p)))).add
      (measurable_snd.mul_const (Iso.angular b q p))
  · intro a _
    have h₁ : Measurable (fun x : Plane => v (.circle x a)) := read_vector_meas hv a
    have h₂ : Measurable (fun x : Plane => Iso.angular b q (.circle x a)) := by
      by_cases h : b = .D
      · simp only [Iso.angular,h,↓reduceIte]
        exact measurable_const
      · simp only [Iso.angular,h,↓reduceIte]
        exact read_meas q a (g:=1) continuous_const
    exact (hF.comp ((measurable_fst.comp measurable_fst).prodMk
      (h₁.comp measurable_snd))).add
      ((measurable_snd.comp measurable_fst).mul (h₂.comp measurable_snd))
  · intro n p a
    exact ⟨_,read_lub hd hv p a,Iso.reading_char hw b q v hmod p a⟩

end Debye

#print axioms Debye.gaussianBox_exists
