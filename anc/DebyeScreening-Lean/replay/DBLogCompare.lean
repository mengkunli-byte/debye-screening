import DBLogCompareOf
import DBLogHat
/-! Exact logarithmic comparison for the square lattice by C∞ finite
elements and a three-circle charge. Only the outermost layer is grounded.
No asymptotic estimate in the displacement or the volume is required. -/
open Finset
noncomputable section
namespace Debye.Grid

theorem log_compare :
    ∃ C : ℝ,0<C ∧ ∀ {n : ℕ} (f v : Heights n),
    (∀ i,0 < groundedEnds i → f i = 0) → (∑ i,v i)=0 →
      (∑ i,v i*f i)^2 ≤ Shell.grad f * (C*(∑i,v i^2) -
        (1/(2*Real.pi))*∑ i,∑ j,v i * v j * Real.log (max 1 (sep (coord i) (coord j)))) :=
  log_compare_of Hat.Log.smooth

#print axioms log_compare
end Debye.Grid
