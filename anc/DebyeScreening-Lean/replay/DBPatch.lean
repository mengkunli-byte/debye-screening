import DBRatioBudget

/-!
# Decay interface at the two finite shielding patches

Take the mesh limit first, then exhaust the plane. The constants are
uniform in the instruments within the marked patches, not in their
distance to a physical wall. The exponent is independent of patch size.
-/
noncomputable section
open Filter
namespace Debye.Grid

def Near (Q q : Square) (j : ℕ) (a : Site (order Q j) → ℝ) :=
  ∀ i, a i ≠ 0 → ‖location Q.center (mesh j) i - q.center‖ ≤ q.radius + 4

def ConnectionDecay (d z bK c : ℝ) :=
  ∀ R : ℝ, 0 < R → ∃ K : ℝ, 0 < K ∧
    ∀ (q r : Square) (D : ℝ), q.radius = R → r.radius = R → Separated q r D →
      10 ≤ D → ∀ δ : ℝ, 0 < δ → ∀ᶠ Q in Square.exhaust, ∀ᶠ j in atTop,
      ∀ a b : Site (order Q j) → ℝ, Near Q q j a → Near Q r j b →
        (stage d z bK Q j).probConnect a b ≤ K^2 * Real.exp (-2*c*D) + δ

end Debye.Grid
