import DBRatioGas
set_option autoImplicit false
open MeasureTheory Debye
noncomputable section
namespace AuditDebye

theorem plasma_decay (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z : ℝ, 0 < z →
    Plasma.Expansions d z ∧ Plasma.Cluster d z (rate d z c₀) :=
  Debye.Plasma.plasma_decay d hd hd1

end AuditDebye

#print axioms AuditDebye.plasma_decay
