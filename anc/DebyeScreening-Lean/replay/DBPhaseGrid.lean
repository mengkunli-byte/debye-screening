import DBAngleWalls
import DBActivate
import DBDirPad
import DBJointSource

/-! A single neutral susceptibility estimate in the free lattice controls
all real phase passages and the true Dirichlet lift. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye
open Grid
variable {d z C : ℝ} {ν : Family} {Z : Partitions}

theorem finiteFamily.neutral_controls (hf : finiteFamily d z ν Z)
    (hd : 0 < d) (hd1 : d < 1) (hz : 0 < z) (hc : 0 < C)
    (h : Grid.NeutralChi d z (renorm d) C) :
    FieldBudget (ν .D) Square.exhaust (2*C) ∧
      ∀ b, PhaseControl b (ν b) (2*C) := by
  have hp : ∀ b q, IsProbabilityMeasure (ν b q) := hf.probability
  have hu := h.control (v:=ν .N) hd hc (fun q => (hf.neumann_mesh hd hd1 q).2.2.1)
  have hg := h.to_whole.to_dir hd hz.le
  have hb := (hf.meshD hd hd1).field hd (hg.field hd (by positivity))
  refine ⟨hb,fun b f hh ε hε => ?_⟩
  rcases hh with rfl|hn
  · exact hb.control f (.inl rfl) ε hε
  filter_upwards [hu f (.inr hn) ε hε,Square.eventual_cover f.2.2] with q hq hs
  exact (hf.angle hd hd1 hz q b f hn hs).trans hq

theorem finiteFamily.select_grid (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (hc : 0 < C) (h : Grid.NeutralChi d z (renorm d) C)
    (hm : Marks.Data ν) (he : Marks.EvenOrder ν) :
    ∃ μ : Law, IsProbabilityMeasure μ ∧ HasVertexExp μ ∧
      ∀ b, MixedLimit Square.exhaust (ν b) μ b ∧ Joint b (ν b) μ ∧ VertexMoments (ν b) μ := by
  obtain ⟨hD,hc'⟩ := hf.neutral_controls hd hd1 hz hc h
  exact hf.joint_selection hd hd1 hm he hD (fun b => ⟨2*C,by positivity,hc' b⟩)

end Debye
