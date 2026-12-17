import DBScreening
import DBRatioPhysical

/-! A separate physical corollary: both charged statistics and the
connected moment on the left are defined entirely by particle sums.
No field law, limit or integral convergence is a hypothesis. -/

namespace Debye.Plasma

theorem plasma_decay (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z : ℝ,0 < z → Expansions d z ∧ Cluster d z (rate d z c₀) :=
  physical_of_screening screening d hd hd1

end Debye.Plasma

#print axioms Debye.Plasma.finite_connected
#print axioms Debye.Plasma.physical_of_screening
#print axioms Debye.Plasma.plasma_decay

