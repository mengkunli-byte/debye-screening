import DBPoleValue
import DBGreenReplace

/-! Common regular part of the lattice and circular Green functions.
This is an iterated, fixed-box ultraviolet statement. -/
open MeasureTheory Finset Filter Topology Real
noncomputable section
namespace Debye.Grid
open Radial GreenCut
variable {q : Square} {k : ℕ} {R d : ℝ} {x : Fin k → Plane}
  {p : ∀ N, Fin k → Row q N} {b : Wall}

theorem replace_lub (C : ∀ i, GreenCut (x i) R) {c : Fin k → ℝ} {f : Test}
    {s₀ : ℝ} {s : ℕ → ℝ} (hd : 0 < d) (hb : b ≠ .P)
    (hx : ∀ i, x i ∈ q.core R) (hs : distinct x R)
    (hp : ∀ i, tracks q (x i) (fun N => p N i))
    (h₀ : IsLUB (Radial.variational b q d
       (fun u => (Probe.test (smooth f C c)).read q (centerProbe b q u))) s₀)
    (hN : ∀ N, IsLUB (scores b d (charged q N f (p N) c)) (s N)) :
    Tendsto (fun N => s N + 2*d*(∑ i,(c i)^2)*(log (mesh N)-Pot.drift)) atTop
      (𝓝 (regularPart b q d f C c s₀)) := by
  have h₁ := drifted_limit C hd hb hx hp h₀ hN
  have h₂ := drifted_value C d b f c hs hx hp
  have h₃ := drifted_energy C d hd b c hs hx hp
  convert ((h₁.add (h₂.const_mul 2)).sub h₃) using 2
  · ring
  · unfold regularPart; ring

end Debye.Grid
#print axioms Debye.Grid.replace_lub
#print axioms Debye.GreenCut.replace_lub
