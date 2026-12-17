import DBRatioGas
import DBScreening
import DBThermo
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

set_option autoImplicit false
open MeasureTheory Debye
noncomputable section
namespace AuditDebye

theorem plasma_decay (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z : ℝ, 0 < z →
    Plasma.Expansions d z ∧ Plasma.Cluster d z (rate d z c₀) :=
  Debye.Plasma.plasma_decay d hd hd1

end AuditDebye

#print axioms AuditDebye.screening
#print axioms AuditDebye.plasma_decay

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
