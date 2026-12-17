import DBPinVessel

/-!
# §5.2, suggested interface for real insertions

Given a vessel P and previous NONEMPTY pin set H (outside the quotient
exception), let X,Y be the next nonempty pin sets in disjoint patches.
If there are no previous pins in a massive box one may still work with
the entry bound, so no theorem is needed here for that case.

The desired output of the patch calculation, before the analytic bounds,
is Effective P H X Y B D E f g.  B is the grounded box obtained by
hard-pinning H to zero. Keep independent dummy variables at H, with a
positive diagonal mass there.  f,g are normalized patch likelihoods,
incorporating the known old zero pin values and depending only on the
exterior of the respective patch. D,E are any deterministic normalizations.
f,g each have a uniform positive mean, normalized to ≥1 by absorbing
the fixed lower constant into D,E.  This file does NOT posit any
universal theorem giving these functions, or any of the analytic bounds.
-/
open Finset MeasureTheory
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι]

structure Effective (P : Vessel ι) (H X Y : Finset ι) (B : RealBox ι) (D E : ℝ)
    (f g : (ι → ℝ) → ℝ) : Prop where
  left : P.amount (H ∪ X) = P.amount H * onePin B.law D f
  right : P.amount (H ∪ Y) = P.amount H * onePin B.law E g
  both : P.amount (H ∪ X ∪ Y) = P.amount H * mixedPin B.law D E f g

theorem Effective.insertion {P : Vessel ι} {H X Y : Finset ι} {B : RealBox ι} {D E : ℝ}
    {f g : (ι → ℝ) → ℝ} (he : Effective P H X Y B D E f g)
    {Z : ℕ → ℕ → ℝ} {i j : ℕ}
    (h₀ : Z i j = P.amount H) (h₁ : Z (i+1) j = P.amount (H ∪ X))
    (h₂ : Z i (j+1) = P.amount (H ∪ Y)) (h₃ : Z (i+1) (j+1) = P.amount (H ∪ X ∪ Y))
    (h : B.Grounded) (hD : 0 < D) (hE : 0 < E)
    (hf : 1 ≤ ∫ x,f x ∂B.law) (hg : 1 ≤ ∫ x,g x ∂B.law)
    {a b : ι → ℝ} {σ : ℝ} {C : ι → ι → ℝ}
    (hu : CoordLip (fun x => σ * a x) f) (hv : CoordLip (fun y => σ * b y) g)
    (hc : ∀ x y, σ^2 * fieldCov B.law x y ≤ C x y) :
    Insertion Z i j a b C := by
  have hp := P.amount_pos H
  have hs : 0 < ∫ x,f x*g x ∂B.law := by
    have hw := P.amount_pos (H ∪ X ∪ Y)
    rw [he.both,mixedPin_eq,←mul_assoc] at hw
    exact pos_of_mul_pos_right hw (by positivity)
  exact ⟨B,f,g,D,E,σ,h,h₀.symm ▸ hp,hD,hE,hf,hg,hs,hu,hv,hc,
    by rw [h₁,h₀,he.left],by rw [h₂,h₀,he.right],by rw [h₃,h₀,he.both]⟩

end Debye.Pins
