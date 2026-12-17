import DBMeshLaw
open MeasureTheory Filter
noncomputable section
namespace Debye.Grid

/-- Finite-volume target on arbitrary coefficients. This is the exact
(no test-dependent slack) operator estimate before the mesh limit. -/
def GridChi (d z bK C : ℝ) : Prop :=
  ∀ᶠ q in Square.exhaust, ∀ᶠ N in (atTop : Filter ℕ), ∀ u : Heights (order q N),
    (∫ x, (∑ i, x i * u i)^2
      ∂(box (order q N) d (act d z bK (mesh N)) 0 .D).law) ≤
       C * N^2 * ∑ i, (u i)^2

theorem grid_integrable {d : ℝ} (hd : 0 < d) (z bK : ℝ) (q : Square) (N : ℕ)
    (u : Heights (order q N)) :
    Integrable (fun x => (∑ i, x i * u i)^2)
      (box (order q N) d (act d z bK (mesh N)) 0 .D).law := by
  have hc := (real_law (order q N) d (act d z bK (mesh N)) 0 .D
    hd le_rfl (Or.inl rfl)).2.2.2
  have hm := memLp_finsetSum Finset.univ (fun i _ => (hc i).mul_const (u i))
  exact hm.integrable_sq

end Debye.Grid

