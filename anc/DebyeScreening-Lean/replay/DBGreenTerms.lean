import DBGreenZero
import DBLogFrequency

/-! The common continuum regular part of a separated charge configuration. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.GreenCut
open Radial

variable {k : ℕ} {R : ℝ}

def circular (b : Wall) (q : Square) (f : Test)
    (x : Fin k → Plane) (c : Fin k → ℝ) (a : ℝ) (u : Test) : ℝ :=
  (Probe.test f).read q (centerProbe b q u) +
    ∑ i, c i * (Probe.circle (x i) a).read q (centerProbe b q u)

def smooth (f : Test) {x : Fin k → Plane} (C : ∀ i, GreenCut (x i) R) (c : Fin k → ℝ) : Test :=
  f.plus (comb (fun i => (C i).g) c)

def avg (b : Wall) (q : Square) (f : Test) (c : Fin k → ℝ) : ℝ :=
  if b = .D then 0 else ((∫ y in q.inside, f.1 y) + ∑ i, c i) / volume.real q.inside

def regularPart (b : Wall) (q : Square) (d : ℝ) (f : Test)
    {x : Fin k → Plane} (C : ∀ i, GreenCut (x i) R) (c : Fin k → ℝ) (s₀ : ℝ) : ℝ :=
  s₀ + 4*d*(∑ i, c i * (∫ y, (C i).T 0 y * (f.1 y - avg b q f c))) -
    2*d*(∑ i, (c i)^2 * (C i).E)

def distinct (x : Fin k → Plane) (R : ℝ) : Prop :=
  ∀ i j, i ≠ j → 2*R < sep (x i) (x j)

end Debye.GreenCut
