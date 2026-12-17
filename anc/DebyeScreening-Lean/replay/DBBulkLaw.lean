import DBAngleData
import DBRatioFixed
import DBPairDensity
import DBEuclidean
import DBFiniteTheorem

/-! # Assembly on a fixed physical activity
This is a conditional reduction. Its only three inputs beyond the stable
parameters are explicitly separated: first-derivative pressure coalescence,
neutral lattice susceptibility and a lattice connection estimate.
The latter never appears in the existence and invariance assertion. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Debye
variable {d z C c : ℝ} {ν : Family} {Z : Partitions} {μ : Law}

def AllLimits (ν : Family) (μ : Law) : Prop :=
  ∀ b, Joint b (ν b) μ ∧ VertexMoments (ν b) μ

theorem finiteFamily.markMesh (hf : finiteFamily d z ν Z) (hd : 0 < d)
    (hd1 : d < 1) : MarkMesh d z (Grid.renorm d) (ν .D) :=
  fun q => MixedLimit.marks (Grid.MixedLimit.fourierInput (hf.dirichlet_mesh hd hd1 q).1 .D)

theorem finiteFamily.lift (hf : finiteFamily d z ν Z)
    (hd : 0 < d) (hd1 : d < 1) (hz : 0 < z) (ho : SingleGap ν)
    (hC : 0 < C) (hχ : Grid.NeutralChi d z (Grid.renorm d) C) :
    ∃ μ : Law, IsProbabilityMeasure μ ∧ HasVertexExp μ ∧
      RealLinear μ ∧ Susceptible μ ∧ EuclideanLaw μ ∧ OS.RP μ ∧ AllLimits ν μ := by
  obtain ⟨μ,hμ,he,hl⟩ := hf.select hd hd1 hz hC hχ ho
  have hp : ∀ b q, IsProbabilityMeasure (ν b q) := hf.probability
  have hm := hf.meshD hd hd1
  obtain ⟨hD,hj,hv⟩ := hl .D
  obtain ⟨hli,hs⟩ := hm.basic hd hj.realLimit
  have hb := (hf.neutral_controls hd hd1 hz hC hχ).1
  have hu := hj.realLimit.operator hb (by positivity) hs
  have hw := hf.euclidean hd hd1 hz (hf.data hd hd1 hz ho) he
    ((hf.even hd hd1 hz).uniform hf hd hd1 .D) (hl .P).2.2 hv hD hu hli
  exact ⟨μ,hμ,he,hli,hu,hw,hm.reflection hd hj,fun b => (hl b).2⟩

theorem finiteFamily.bulk (hf : finiteFamily d z ν Z)
    (hd : 0 < d) (hd1 : d < 1) (hz : 0 < z) (ho : SingleGap ν)
    (hC : 0 < C) (hχ : Grid.NeutralChi d z (Grid.renorm d) C)
    (hc : 0 < c) (hpath : Grid.ConnectionDecay d z (Grid.renorm d) c) :
    ∃ μ : Law, Bulk μ c ∧ FixedWindows μ c ∧ AllLimits ν μ := by
  obtain ⟨μ,hμ,_,hl,hs,he,_,hv⟩ := hf.lift hd hd1 hz ho hC hχ
  have hp : ∀ b q, IsProbabilityMeasure (ν b q) := hf.probability
  have hg := hχ.to_whole.to_dir hd hz.le
  have hwin := (Grid.score_test hd hd1 z _).mesh hd hz.le (by positivity) hc.le hg hpath
  have hm := hf.meshD hd hd1
  obtain ⟨hr,ho,hg₁,hg₂⟩ := hm.spectral hd (hv .D).1 hc he hl hs hwin
  have hx := hf.markMesh hd hd1
  have hv' : MarkLimit Square.exhaust (ν .D) μ := (hv .D).2.marks
  have ht := ((Grid.score_marks hd hd1 z _).mesh hd hz.le (by positivity) hg hpath).limit hx hv'
  have hu := ((Grid.score_fixed hd hd1 z _).mesh hd hz.le (by positivity) hg hpath).limit hx hv'
  exact ⟨μ,⟨hμ,hl,hs,he,hr,ho,ht,hu.density hx hv',hg₁,hg₂⟩,
    hm.mixing (hv .D).1 hwin,hv⟩

theorem screening_at {d z C c : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hz : 0 < z)
    (ho : ∀ ν Z, finiteFamily d z ν Z → SingleGap ν)
    (hC : 0 < C) (hχ : Grid.NeutralChi d z (Grid.renorm d) C)
    (hc : 0 < c) (hpath : Grid.ConnectionDecay d z (Grid.renorm d) c) :
    (∃ ν Z, finiteFamily d z ν Z) ∧
    ∃ μ : Law, Bulk μ c ∧ ∀ ν Z, finiteFamily d z ν Z →
        identification d z ν Z ∧ AllLimits ν μ := by
  obtain ⟨ν,Z,hf,_,hi,hu⟩ := finite_theorem hd hd1 hz
  obtain ⟨μ,hb,_,hv⟩ := hf.bulk hd hd1 hz (ho ν Z hf) hC hχ hc hpath
  refine ⟨⟨ν,Z,hf⟩,μ,hb,?_⟩
  intro ν' Z' h
  obtain ⟨rfl,rfl⟩ := hu ν' Z' h
  exact ⟨hi,hv⟩

end Debye
