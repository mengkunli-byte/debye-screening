import DBThermo
set_option autoImplicit false
open MeasureTheory Debye
noncomputable section
namespace AuditDebye

theorem thermodynamic {d z : ℝ} (hd : 0 < d) (ht : d < 1) (hz : 0 < z) :
    (∃ (ν : Family) (Z : Partitions), finiteFamily d z ν Z ∧
      (∀ b q, 0 < Z b q ∧ IsProbabilityMeasure (ν b q) ∧ HasVertexExp (ν b q)) ∧
      identification d z ν Z ∧
      (∀ ν' Z', finiteFamily d z ν' Z' → ν = ν' ∧ Z = Z')) ∧
    ∃ μ : Law, IsProbabilityMeasure μ ∧ HasVertexExp μ ∧ RealLinear μ ∧
      Susceptible μ ∧ EuclideanLaw μ ∧ OS.RP μ ∧
      ∀ ν Z, finiteFamily d z ν Z → identification d z ν Z ∧
        ∀ b, Joint b (ν b) μ ∧ VertexMoments (ν b) μ :=
  ⟨finite_theorem hd ht hz, thermodynamic_limit hd ht hz⟩

end AuditDebye

#print axioms AuditDebye.thermodynamic
