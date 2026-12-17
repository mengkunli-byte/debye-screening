import DBGridMarks
import DBReflection

/-! The lifted real field inhabits Sample at every D mesh. No lattice
convergence is assumed in the normalization or reflection proofs. -/
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Debye.Grid

def mesh (N : ℕ) : ℝ := (N : ℝ)⁻¹

def act (d z bK a : ℝ) : ℝ := z * a^2 * amplitude d bK a

def dirichlet (d z bK : ℝ) (q : Square) (N : ℕ) : Law :=
  (box (order q N) d (act d z bK (mesh N)) 0 .D).law.map
    (sample q.center (mesh N) d bK)

lemma dirichlet_prob {d : ℝ} (hd : 0 < d) (z bK : ℝ) (q : Square) (N : ℕ) :
    IsProbabilityMeasure (dirichlet d z bK q N) := by
  have := (real_law (order q N) d (act d z bK (mesh N)) 0 .D hd le_rfl (Or.inl rfl)).2.1
  exact (Measure.isProbabilityMeasure_map_iff (sample_measurable _ _ _ _).aemeasurable).2 this

theorem dirichlet_rp {d : ℝ} (hd : 0 < d) (z bK : ℝ) (q : Square)
    (hc : q.center = 0) (N : ℕ) : OS.RP (dirichlet d z bK q N) := by
  intro F hF
  have hm : Measurable (fun x : Sample => conj (F (OS.reflect x.1)) * F x.1) :=
    (Complex.continuous_conj.measurable.comp
      (hF.measurable.comp (OS.measurable_reflect.comp measurable_fst))).mul
        (hF.measurable.comp measurable_fst)
  unfold OS.bracket dirichlet
  rw [integral_map (sample_measurable _ _ _ _).aemeasurable hm.aestronglyMeasurable, hc]
  exact mesh_RP ⌊q.radius * (N:ℝ)⌋₊ _ _ _ _ .D hd le_rfl (Or.inl rfl)
    (show 0 ≤ mesh N by unfold mesh; positivity) F hF
end Debye.Grid
