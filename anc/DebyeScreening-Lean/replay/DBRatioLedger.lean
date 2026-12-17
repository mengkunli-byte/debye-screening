import DBRatioStride
/-! The mixed increment for any nonempty old history, using the actual
discrete distribution of exposure to each of the two disjoint rims. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}

variable {e : Site n} {ℓ : ℕ} {M Z V bK : ℝ} {Y : Finset (Site n)}

lemma Local.panels (h : Local B H X c N ℓ d bK M Z V t A b) :
    ∃ W : ∀ j : Fin N,SquareBlock n (side j),
      ∀ j : Fin N, RingBox (W j) c (index j) N := by
  have hv (j : Fin N) : ∃ P : SquareBlock n (side j),RingBox P c (index j) N :=
    h.block (by unfold index;omega) (by unfold index;omega)
  exact Classical.skolem.mp hv

theorem Local.averaged {Q : Vessel (Site n)}
    (u : Local Q.B H X c N ℓ d bK M Z V t A b)
    (v : Local Q.B H Y e N ℓ d bK M Z V t A b)
    (hce : 10*N ≤ rangeOf c e) (hh : H.Nonempty)
    {D : RealBox (Site n)} (hr : D.Grounded)
    {W : ℕ → ℕ → ℝ} {r s : ℕ}
    (h₀ : W r s = Q.amount H) (h₁ : W (r+1) s = Q.amount (H ∪ X))
    (h₂ : W r (s+1) = Q.amount (H ∪ Y)) (h₃ : W (r+1) (s+1) = Q.amount (H ∪ X ∪ Y))
    (hl : ∀ x ∉ H,∀ y ∉ H, fieldCov (ground Q.B H).law x y ≤ fieldCov D.law x y) :
    Averaged W r s (allow c N (price d bK M Z V ℓ)) (allow e N (price d bK M Z V ℓ))
      (current D hr (((N:ℝ)⁻¹)^2) (sq_nonneg _)).kernel := by
  obtain ⟨U,hU⟩ := u.panels
  obtain ⟨F,hF⟩ := v.panels
  have hn := price_nn u.small u.strength bK M V ℓ
  refine ⟨N,N,u.unit,v.unit,(fun i => visit (U i) N (price d bK M Z V ℓ)),
    (fun i => visit (F i) N (price d bK M Z V ℓ)),fun _ => visit_nn _ _ hn,
    fun _ => visit_nn _ _ hn,visit_cost U hU hn,visit_cost F hF hn,?_⟩
  intro i j
  obtain ⟨_,hd,hd',hu⟩ := u.bill hh (hU i)
  obtain ⟨_,he,he',hv⟩ := v.bill hh (hF j)
  exact Q.insert_ledger hh ((hU i).inside u.pins) ((hF j).inside v.pins)
    (ring_split (hU i) (hF j) u.focus.sub hce) hr (sq_nonneg _)
    h₀ h₁ h₂ h₃ hd he hd' he'
    (by rw [visit_eq u.unit];exact hu) (by rw [visit_eq v.unit];exact hv) hl

#print axioms Local.averaged

end Debye.Slits
