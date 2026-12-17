import DBHatBlend
import DBLogThree
/-! Unit mesh data for the logarithmic comparison. -/
open Filter Topology Finset
noncomputable section
namespace Debye.Grid

def coord {n : ℕ} (i : Site n) : Plane := ((i.1.val:ℝ),(i.2.val:ℝ))
def tri (x : ℝ) := max 0 (1 - |x|)

def interp {n : ℕ} (f : Heights n) (x : Plane) : ℝ :=
  ∑ i, (tri (x.1-(coord i).1) * tri (x.2-(coord i).2)) * f i

def SmoothInterpolation : Prop :=
  ∀ {n : ℕ} (f : Heights n), (∀ i,0 < groundedEnds i → f i = 0) →
    ∃ (u : ℕ → Test) (L : ℕ → ℝ) (C : ℝ),
      Tendsto L atTop (𝓝 1) ∧
      (∀ m,Radial.pair (u m).1 (u m).1 ≤ L m * Shell.grad f) ∧
      (∀ m x,|(u m).1 x| ≤ C) ∧
      (∀ x,Tendsto (fun m => (u m).1 x) atTop (𝓝 (interp f x)))

def LogComparison : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ {n : ℕ} (f v : Heights n),
    (∀ i,0 < groundedEnds i → f i = 0) → (∑ i,v i)=0 →
      (∑ i,v i*f i)^2 ≤ Shell.grad f * (C*(∑i,v i^2) -
        (1/(2*Real.pi))*∑ i,∑ j,v i * v j * Real.log (max 1 (sep (coord i) (coord j))))
end Debye.Grid
