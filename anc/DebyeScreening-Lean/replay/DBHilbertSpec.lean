import DBOSForm
/-! # Specification of the OS completion
Dense range and the bracket fix the completion up to a unique unitary.
Time translations on the dense cylinder image are required explicitly.
-/
open MeasureTheory
noncomputable section
namespace Debye.OS

def HilbertGap (μ : Law) (c : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (image : Functional → H) (U : ℝ → H →L[ℂ] H),
    Dense (image '' {F | Cylinder F}) ∧
    (∀ F G, Cylinder F → Cylinder G → inner ℂ (image F) (image G) = bracket μ F G) ∧
    (∀ F, Cylinder F → ∀ t, 0 ≤ t → U t (image F) = image (F ∘ shift t)) ∧
    SymmetricFlow U ∧
    (∀ x, ContinuousOn (fun t => U t x) (Set.Ici 0)) ∧
    (∀ t, 0 ≤ t → ∀ x, ‖U t x‖ ≤ ‖x‖ ∧ 0 ≤ (inner ℂ x (U t x)).re) ∧
    (let v := image (fun _ => 1)
     inner ℂ v v = 1 ∧ (∀ t, 0 ≤ t → U t v = v) ∧
     (∀ t, 0 ≤ t → ∀ x, inner ℂ v x = 0 → ‖U t x‖ ≤ Real.exp (-c*t) * ‖x‖) ∧
     (∀ t, 0 < t → ∀ x, U t x = x → x = inner ℂ v x • v) ∧
     (∀ t, 0 ≤ t → ∀ x, U t x = 0 → x = 0))

end Debye.OS
