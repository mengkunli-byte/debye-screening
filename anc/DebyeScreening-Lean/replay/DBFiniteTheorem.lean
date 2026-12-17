import DBFiniteBuild
import DBVertexBuild

/-! # Finite Debye–screening theorem

Unconditional (in the stable range): construction, normalization,
realization independence, all exponential moments at fixed volume,
and planar plasma normalization and insertion identities.
No infinite-volume conclusion is taken or asserted here. -/
open MeasureTheory
noncomputable section
namespace Debye

theorem finite_exists {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (z : ℝ) :
    ∃ ν Z, finiteFamily d z ν Z :=
  finite_of_vertex hd hd1 (fun _ _ _ _ _ _ hg => hg.vertex_exists hd hd1) z

theorem finite_theorem {d z : ℝ} (hd : 0 < d) (hd1 : d < 1) (hz : 0 < z) :
    ∃ (ν : Family) (Z : Partitions), finiteFamily d z ν Z ∧
      (∀ b q, 0 < Z b q ∧ IsProbabilityMeasure (ν b q) ∧ HasVertexExp (ν b q)) ∧
      identification d z ν Z ∧
      (∀ ν' Z', finiteFamily d z ν' Z' → ν = ν' ∧ Z = Z') := by
  obtain ⟨ν,Z,h⟩ := finite_exists hd hd1 z
  exact ⟨ν,Z,h,fun b q => ⟨(h b q).normalized.1,h.probability b q,(h b q).hasExp hd hd1⟩,
    identify_plane hd hd1 hz h,fun _ _ h' => h.unique h'⟩

end Debye

#print axioms Debye.finite_exists
#print axioms Debye.finite_theorem
