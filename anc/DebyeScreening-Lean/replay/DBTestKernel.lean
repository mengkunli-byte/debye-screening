import DBUvProd

/-! Fourier densities of fields and integrated vertices. -/
open MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Debye
open Grid Contour
variable {k l : ℕ} {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]

def jointK (μ : Measure Ω) (L : Ω → ℂ) (Y : Ω → A → ℂ) (x : A) :=
  ∫ ω, L ω * Y ω x ∂μ

def pureK (μ : Measure Ω) (Y : Ω → A → ℂ) (x : A × A) :=
  ∫ ω, Y ω x.1 * conj (Y ω x.2) ∂μ

def testPhase (X : Ω → Probe → ℝ) (c : Fin l → ℝ) (f : Fin l → Test) (ω : Ω) :=
  phase (∑ i, c i * X ω (.test (f i)))

def ringPhase (X : Ω → Probe → ℝ) (d a : ℝ) (s : Fin k → Bool)
    (ω : Ω) (y : Fin k → Plane) :=
  (a^(-d))^k • phase (∑ i, charge (s i) * X ω (.circle (y i) a))

def mixedRing (μ : Measure Ω) (X : Ω → Probe → ℝ) (d a : ℝ) (c : Fin l → ℝ)
    (f : Fin l → Test) (s : Fin k → Bool) :=
  jointK μ (testPhase X c f) (ringPhase X d a s)

end Debye
