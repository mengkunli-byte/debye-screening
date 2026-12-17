import DBMeshLaw

/-! Finite mesh targets for signed products and unsmearing. All bounds
are eventual first in the box, then for small mesh within each box. -/
open MeasureTheory Filter
noncomputable section
namespace Debye

def MeshProducts (d z bK c : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (q r : Square) (D : ℝ), UnitPair q r D →
    ∀ (i j : ℕ), i+j ≤ k →
      ∀ (s : Fin i → Bool) (t : Fin j → Bool) (w : Fin i → Weight) (u : Fin j → Weight),
        (∀ l, Weight.localTo (w l) q ∧ Weight.unitBound (w l)) →
        (∀ l, Weight.localTo (u l) r ∧ Weight.unitBound (u l)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ Q in Square.exhaust, ∀ᶠ N in atTop,
          ‖ccov (Grid.dirichlet d z bK Q N) (vertexProd s w) (vertexProd t u)‖ ≤
            C * Real.exp (-c*D) + ε

def MeshSingles (d z bK c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (s t : Bool) (q r : Square) (D : ℝ), UnitPair q r D →
    ∀ w u : Weight, Weight.localTo w q → Weight.localTo u r →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ Q in Square.exhaust, ∀ᶠ N in atTop,
        ‖ccov (Grid.dirichlet d z bK Q N) (Vertex w s) (Vertex u t)‖ ≤
          C * Real.exp (-c*D) * (∫ x, ‖w x‖) * (∫ x, ‖u x‖) + ε

end Debye
