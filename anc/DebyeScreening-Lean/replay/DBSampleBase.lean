import DBLiftRisk
/-! The sample and full averages are over arbitrary finite index sets;
samples are ordered tuples with replacement. -/
noncomputable section
open Finset MeasureTheory
namespace Debye.Sampling

def delta {κ Ω : Type} [Fintype κ] {n : ℕ} (X : κ → Ω → ℝ) (w : Fin n → κ) (x : Ω) :=
  (∑ j, X (w j) x) / (n:ℝ) - (∑ i, X i x) / (Fintype.card κ:ℝ)

def twelveCost : ℝ := (6:ℝ)^12 * 12 * (2:ℝ)^13

lemma twelveCost_pos : 0 < twelveCost := by unfold twelveCost; positivity

end Debye.Sampling
