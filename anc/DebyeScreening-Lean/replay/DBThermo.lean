import DBAssembly
import DBChi
/-! The thermodynamic limit as an unconditional consequence of recovery.
This file does not assume or assert the final exponential rate. -/
open MeasureTheory Filter
noncomputable section
namespace Debye
open Grid
variable {d z:ℝ}

theorem estimable (hd:0<d) (ht:d<1) (_hz:0<z) : Estimable d z := by
  let d₀ := (d+1)/2
  have hh : d<d₀ := by dsimp [d₀];linarith
  have ht₀ : d₀<1 := by dsimp [d₀];linarith
  obtain ⟨C,hC,h⟩ := Grid.predict hd hh ht₀ (targetVariance d d₀ z (renorm d))
  exact ⟨d₀,C,hd.trans hh,hh,ht₀,hC.le,h⟩

theorem thermodynamic_limit (hd:0<d) (ht:d<1) (hz:0<z) :
    ∃ μ : Law, IsProbabilityMeasure μ ∧ HasVertexExp μ ∧ RealLinear μ ∧
      Susceptible μ ∧ EuclideanLaw μ ∧ OS.RP μ ∧
      ∀ ν Z, finiteFamily d z ν Z → identification d z ν Z ∧ AllLimits ν μ := by
  obtain ⟨C,hC,h,_,_⟩ := Grid.chi hd ht hz (renorm d)
  exact infinite_law hd ht hz hC h

#print axioms estimable
#print axioms thermodynamic_limit
end Debye

