import DBMassTheta
import DBMassShell
import DBWarm
/-! Scalar scale selection for a given favourable shell. -/
noncomputable section
open Filter Real
namespace Debye.Mass
open Grid Cross

def gross (n t D h U X : ℝ) := 2*((2*t+4*D)*(n^2*U))+2*(h^2*X)*(n^2*U)
def priceCap (n t X y I P : ℝ) :=
  (extra (t*n^2) + t/2 * (P + n^2*(π^2/2)*(X/n^2))) / (y-1) + I
def sharp (n t D h U L X η T R : ℝ) :=
  2*(2*t*(n^2*U) + U*R + U*((1+D*η*L)*R+n^2*(8*D*(η/T)^2))/η) + 2*(h^2*X)*(n^2*U)

def feasible (d C A I ε : ℝ) (B r N : ℕ) : Prop :=
  let n := (side (B*r*N) : ℝ)
  let t := heat (B*r)*(mesh N)^2
  let D := A/(N:ℝ)^2
  let X := C*N^2
  let y := nextZ d r
  let h₀ := stiffness d/(N:ℝ)^2
  let U₀ := 9*(N:ℝ)^2/(stiffness d)^2
  let R := priceCap n t X y (I*r) (gross n t D h₀ U₀ X)
  1 < y ∧ y ≤ 4 ∧ t ≤ (mesh N)^2 ∧
  ∃ l h U L η T : ℝ, 0 < l ∧ l ≤ n ∧ 0 < h ∧ h*l^2 = stiffness d ∧ 0 < U ∧
    9 ≤ h^2*l^2*U ∧ h^2*U*L = 1 ∧ 0 < T ∧ T ≤ 1 ∧ T*L*D ≤ 1/2 ∧ 0 < η ∧ η ≤ T ∧
    extra (t*n^2) + t/2 * (sharp n t D h U L X η T R + n^2*(π^2/2)*(X/n^2)) ≤ ε^2/4

end Debye.Mass
