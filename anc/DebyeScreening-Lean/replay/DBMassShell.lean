import DBBulk
noncomputable section
open MeasureTheory Filter Real Finset
namespace Debye.Mass
open Grid Cross
def nextZ (d : ℝ) (r : ℕ) := (((r+1:ℕ):ℝ) / (r:ℝ))^(2-d:ℝ)
def SmallIncrement (d bK : ℝ) : Prop :=
  ∀ B : ℕ,0 < B → ∃ C : ℝ,0 < C ∧ ∃ᶠ r : ℕ in atTop,
    ∀ᶠ N : ℕ in atTop,
      let p := centerPin (B*r*N)
      let a := act d 1 bK (mesh N)
      (∫ x,a * ∑ i,cos (x i) ∂freeLaw p d (nextZ d r * a)) -
      (∫ x,a * ∑ i,cos (x i) ∂freeLaw p d a) ≤ C*r
end Debye.Mass
