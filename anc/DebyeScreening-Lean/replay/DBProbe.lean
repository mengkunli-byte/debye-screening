import DBBase
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Positivity

open MeasureTheory Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace Debye

/-- The Euclidean distance is used for energy, separation, and logarithms.
The different product norm in DBBase is used for axis-aligned boxes. -/
def sep (x y : Plane) : ℝ :=
  Real.sqrt ((x.1-y.1)^2 + (x.2-y.2)^2)

def stiffness (d : ℝ) : ℝ := (4 * Real.pi * d)⁻¹

def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

def Square.core (q : Square) (r : ℝ) : Set Plane :=
  {x | ‖x - q.center‖ + r < q.radius}

def Square.window (q : Square) : Weight where
  toFun := q.inside.indicator (fun _ => (1 : ℂ))
  bdd := by
    refine ⟨1, fun x => ?_⟩
    by_cases h : x ∈ q.inside <;> simp [h]
  meas := by
    have h : MeasurableSet q.inside := (isOpen_lt (by fun_prop) continuous_const).measurableSet
    exact measurable_const.indicator h
  compact := by
    have h : IsCompact q.closed := by
      simpa [Square.closed,Metric.closedBall, dist_eq_norm] using isCompact_closedBall q.center q.radius
    refine HasCompactSupport.of_support_subset_isCompact h ?_
    intro x hx
    by_contra hb
    have hq : x ∉ q.inside := fun hi => hb (show ‖x - q.center‖ ≤ q.radius from le_of_lt (show ‖x - q.center‖ < q.radius from hi))
    exact hx (Set.indicator_of_notMem hq _)

/-- The linear probes at finite volume include circle averages; only circles
strictly inside the box are observed. Invalid probes have the zero value. -/
inductive Probe
  | test : Test → Probe
  | circle : Plane → ℝ → Probe

def Probe.read (q : Square) (u : Plane → ℝ) : Probe → ℝ
  | .test f => ∫ x in q.inside, f.1 x * u x
  | .circle x ε =>
    if 0 < ε ∧ x ∈ q.core ε then
      Real.circleAverage (fun z : ℂ => u (z.re,z.im)) ⟨x.1,x.2⟩ ε
    else 0

/-- A closed form which makes no particular eigenbasis or additive constant choice.
The convention N removes the constant mode. P uses the full-plane homogeneous
energy for neutralized probes. D uses test functions compactly supported in Q. -/
def energy (d : ℝ) (U : Set Plane) (u : Test) : ℝ :=
  stiffness d * ∫ x in U,
    (fderiv ℝ u.1 x (1,0))^2 + (fderiv ℝ u.1 x (0,1))^2

def energyRegion (b : Wall) (q : Square) : Set Plane :=
  if b = .P then Set.univ else q.inside

def allowed (b : Wall) (q : Square) (u : Test) : Prop :=
  b = .D → tsupport u.1 ⊆ q.inside

def centerProbe (b : Wall) (q : Square) (u : Test) : Plane → ℝ :=
  if b = .D then u.1 else fun x => u.1 x - (⨍ y in q.inside, u.1 y)

def gaussianEnergySet (b : Wall) (q : Square) (d : ℝ) {n : ℕ}
    (p : Fin n → Probe) (a : Fin n → ℝ) : Set ℝ :=
  {v | ∃ u : Test, allowed b q u ∧
    v = 2 * (∑ i, a i * (p i).read q (centerProbe b q u)) -
      energy d (energyRegion b q) u}

def angleFactor (b : Wall) (q : Square) {n : ℕ}
    (p : Fin n → Probe) (a : Fin n → ℝ) : ℂ :=
  if b = .D then 1 else
    (2 * Real.pi : ℝ)⁻¹ • ∫ θ in (0:ℝ)..2*Real.pi,
      phase (θ * (∑ i, a i * (p i).read q 1))

variable {Ω : Type} [MeasurableSpace Ω]

/-- The untilted experiment is completely prescribed by its finite-dimensional
characteristic functions. The angle is a *single* independent uniform angle,
not a family of independent per-site phases. An IsLUB, rather than an
unconditional sSup, keeps boundedness part of the specification. -/
def GaussianBox (b : Wall) (q : Square) (d : ℝ) (μ : Measure Ω)
    (X : Ω → Probe → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ Measurable X ∧
  (∀ ε : ℝ, 0 < ε → Measurable (fun r : Ω × Plane => X r.1 (.circle r.2 ε))) ∧
  ∀ (n : ℕ) (p : Fin n → Probe) (a : Fin n → ℝ),
    ∃ v, IsLUB (gaussianEnergySet b q d p a) v ∧
    (∫ ω, phase (∑ i, a i * X ω (p i)) ∂μ) =
      (Real.exp (-v/2) : ℂ) * angleFactor b q p a

def regularized (q : Square) (d ε : ℝ) (w : Weight) (x : Probe → ℝ) : ℂ :=
  ε ^ (-d) • ∫ y in q.core ε, w y * phase (x (.circle y ε))

def VertexLimit (q : Square) (d : ℝ) (μ : Measure Ω)
    (X : Ω → Probe → ℝ) (V : Ω → Weight → ℂ) : Prop :=
  Measurable V ∧ ∀ w,
    MemLp (fun ω => V ω w) 2 μ ∧
    (∀ ε, 0 < ε → MemLp (fun ω => regularized q d ε w (X ω)) 2 μ) ∧
    Tendsto (fun ε : ℝ => ∫ ω, ‖regularized q d ε w (X ω) - V ω w‖ ^ 2 ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0)

def logTilt (q : Square) (z : ℝ) (V : Ω → Weight → ℂ) (ω : Ω) : ℝ :=
  z * (V ω q.window).re

def rawSample (X : Ω → Probe → ℝ) (V : Ω → Weight → ℂ) (ω : Ω) : Sample :=
  (fun f => X ω (.test f), V ω)

/-- Finite-volume mathematical model, not a convergence or mixing hypothesis. -/
def FiniteLaw (d z : ℝ) (b : Wall) (q : Square) (ν : Law) (Z : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (X : Ω → Probe → ℝ) (V : Ω → Weight → ℂ),
    GaussianBox b q d μ X ∧ VertexLimit q d μ X V ∧
    Integrable (fun ω => Real.exp (logTilt q z V ω)) μ ∧
    Z = (∫ ω, Real.exp (logTilt q z V ω) ∂μ) ∧
    ν = (μ.tilted (logTilt q z V)).map (rawSample X V)

end Debye
