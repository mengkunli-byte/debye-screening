import DBScreening
set_option autoImplicit false
open MeasureTheory Debye
noncomputable section
namespace AuditDebye

theorem screening :
  ∀ d : ℝ, 0 < d → d < 1 → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ z : ℝ, 0 < z →
      (∃ (ν : Family) (Z : Partitions), finiteFamily d z ν Z) ∧
      ∃ μ : Law, Bulk μ (rate d z c₀) ∧
        ∀ (ν : Family) (Z : Partitions), finiteFamily d z ν Z →
          identification d z ν Z ∧ ∀ b, Joint b (ν b) μ ∧ VertexMoments (ν b) μ :=
  Debye.screening

end AuditDebye

#print axioms AuditDebye.screening
