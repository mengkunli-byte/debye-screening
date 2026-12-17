import DBGridFree
import DBMeshLaw
/-! # Variational targets of the two discrete Gaussian walls

The Neumann convention subtracts the common mean.  Angle factors are
separate from the centered Gaussian score.  Real tests are point-sampled;
this is not the discretization of a Borel vertex weight. -/
open Finset
noncomputable section
namespace Debye.Grid

def centerAt (b : Wall) {n : ℕ} (u : Heights n) :=
  if b = .D then u else centered u

def testArray (q : Square) (N : ℕ) (f : Test) : Heights (order q N) :=
  fun i => mesh N ^ 2 * f.1 (location q.center (mesh N) i)

def scores {n : ℕ} (b : Wall) (d : ℝ) (v : Heights n) : Set ℝ :=
  {y | ∃ u : Heights n, y = 2 * (∑ i, v i * centerAt b u i) - (box n d 0 0 b).q u}

theorem scores_D {n : ℕ} {d : ℝ} (hd : 0 < d) (v : Heights n) :
    IsLUB (scores .D d v) ((box n d 0 0 .D).dualVar (RealBox.source v)) := by
  have hg := grounded n d 0 0 .D hd le_rfl (Or.inl rfl)
  simpa only [scores,centerAt,ite_true,RealBox.source_apply] using
    (box n d 0 0 .D).dualVar_isLUB hg (RealBox.source v)

theorem scores_N {n : ℕ} {d : ℝ} (hd : 0 < d) (p : Site n) (v : Heights n) :
    IsLUB (scores .N d v) ((anchor p d).dualVar (sourceN v)) := by
  simpa [scores,centerAt] using anchor_lub p d hd v

end Debye.Grid
