import DBTwistActivate
import DBTwistLimit
import DBUvVolume

/-! The limiting displaced characteristic functions are determined by
the common signed mark moments, with no Neumann or plane infrared limit
for the real field assumed. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye

def oneSource (ν : Law) (g : Test) {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight) :=
  ∫ x, phase (RealField g x) * vertexProd s w x ∂ν

def NearSource (d : ℝ) (v : Square → Law) (μ : Law) : Prop :=
  ∀ (f : Test) {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight),
    Tendsto (fun q => oneSource (v q) (f.source d) s w) Square.exhaust
      (𝓝 (oneSource μ (f.source d) s w))

variable {d z : ℝ} {ν : Family} {Z : Partitions} {μ : Law} {k : ℕ} {b : Wall}

theorem finiteFamily.source_formula (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    [IsProbabilityMeasure μ] (he : HasVertexExp μ)
    (hu : UniformVertexExp (ν b) Square.exhaust) (h : VertexMoments (ν b) μ)
    (f : Test) (s : Fin k → Bool) (w : Fin k → Weight) :
    Tendsto (fun q => oneSource (ν b q) (f.source d) s w) Square.exhaust
      (𝓝 (sourceMass d f * ∫ a, tiltedMark z f s w a ∂μ)) := by
  have : ∀ q, IsProbabilityMeasure (ν b q) := hf.probability b
  have hv := fun q => (hf b q).hasExp hd hd1
  have ht := MarkLimit.twist (v:=ν b) (μ:=μ) (l:=Square.exhaust) h.marks hv he hu z (residue f true) (residue f false)
    (fun i => liftWeight f (s i) (w i)) s
  refine (ht.const_mul (sourceMass d f)).congr' ?_
  filter_upwards [Square.eventual_cover f.2.2] with q hq
  exact ((hf b q).shift hd hd1 hq s w).symm

theorem finiteFamily.near_source (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    [IsProbabilityMeasure μ] (he : HasVertexExp μ)
    (hu : ∀ b, UniformVertexExp (ν b) Square.exhaust) (h : ∀ b, VertexMoments (ν b) μ)
    {l : Filter Square} [l.NeBot] (hl : l ≤ Square.exhaust)
    (hm : MixedLimit l (ν .D) μ .D) (b : Wall) : NearSource d (ν b) μ := by
  intro f k s w
  have hD := hf.source_formula hd hd1 he (hu .D) (h .D) f s w
  have h' : Tendsto (fun q => oneSource (ν .D q) (f.source d) s w) l
      (𝓝 (oneSource μ (f.source d) s w)) := by
    simpa only [oneSource,Grid.charMixed,Grid.probeMix,Fintype.sum_unique,one_mul]
      using hm 1 k (fun _ => 1) (fun _ => f.source d) s w (.inl rfl)
  rw [tendsto_nhds_unique h' (hD.mono_left hl)]
  exact hf.source_formula hd hd1 he (hu b) (h b) f s w

end Debye
#print axioms Debye.finiteFamily.near_source
