import DBRatioInvoicePrice
/-! With the ON bound, the harmonic ramp and the local mean estimate,
the old and the newly slit partition factors give a complete receipt. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}

variable {V M Z bK : ℝ} {L : Finset (Fin m)} {ℓ : ℕ}

lemma old_covers (hs : Covers P L H (P.points\X)) : Covers P L H P.points :=
  fun i hi => hs i (hi.imp (fun h h' => h (sdiff_subset h')) id)

theorem RingBox.receipt (u : RingBox P c R N) (u' : Data d bK M Z N t A m)
    (hs : Covers P L H (P.points\X)) (hL : L.card ≤ ℓ)
    (hf : Focus B (box n d A t b) P.points) (h : Admits B Hᶜ)
    (hv : (∫ x,(∑ i∈P.points,x i)^2 ∂(ground B H).law) ≤ V*(N:ℝ)^4)
    (hx : ∀ i∈X,rangeOf c i ≤ N) :
    Receipt (ground B H) P.points X (rim P.points N)
      (budget d bK M Z ℓ) (rate d bK M Z ℓ) (shock d) (energyPrice d V) := by
  have h₀ := admits_all (ground_grounded _ _ h) P.points
  have h₁ := hf.admit h₀
  refine ⟨rim_nn u'.unit.le _,budget_pos _ _ _ _ _,rate_nn u'.small u'.strength _ _ _,
    shock_nn _,?_,?_,hf.tip h₀ (u.shock_bound h₁ u'.mass hx),
    u.mean hf h u'.mass u'.act hv hx⟩
  · rw [hf.old h₀]
    have he (x) :
        extension (ground (box n d A t b) H) P.points (wipe P.points x) =
          extension (ground (box n d A t b) H) P.points x :=
      ext_eq h₁ fun i hi => by simp [wipe,hi]
    have hh := u'.phase (old_covers hs) hL h₁ Subset.rfl u.inner
    simp only [he] at hh
    exact hh
  · rw [hf.new h₀]
    exact u'.phase hs hL (h₁.mono sdiff_subset) sdiff_subset
      (fun i hi => u.inner i (sdiff_subset hi))

def price (d bK M Z V : ℝ) (ℓ : ℕ) :=
  fee (budget d bK M Z ℓ) (rate d bK M Z ℓ) (shock d) (energyPrice d V)

lemma price_nn (hd : d < 1) (hz : 0 ≤ Z) (bK M V : ℝ) (ℓ : ℕ) :
    0 ≤ price d bK M Z V ℓ := by
  have := rate_nn hd hz bK M ℓ
  have := budget_pos d bK M Z ℓ
  have := shock_nn d
  unfold price fee
  positivity

theorem RingBox.bill (u : RingBox P c R N) (u' : Data d bK M Z N t A m)
    (hs : Covers P L H (P.points\X)) (hL : L.card ≤ ℓ)
    (Q : Vessel (Site n)) (hf : Focus Q.B (box n d A t b) P.points) (h : H.Nonempty)
    (hv : (∫ x,(∑ i∈P.points,x i)^2 ∂(ground Q.B H).law) ≤ V*(N:ℝ)^4)
    (hx : ∀ i∈X,rangeOf c i ≤ N) :
    ∃ D : ℝ,0 < D ∧ D ≤ Q.amount (H ∪ X) / Q.amount H ∧
      CoordLip (fun i => price d bK M Z V ℓ * rim P.points N i)
        (Pins.charge Q.B H P.points X D) := by
  have hl : N ≤ R := by have := u.small; omega
  apply Q.receipt h (fun i hi => u.mem.mpr ((hx i hi).trans hl))
  refine u.receipt u' ?_ hL hf (Q.interior H h) hv (fun i hi => hx _ (sdiff_subset hi))
  intro i hi
  apply hs i
  exact hi.imp (fun h h' => h (mem_sdiff.mpr
    ⟨(mem_sdiff.mp h').1,fun h'' => (mem_sdiff.mp h').2 (sdiff_subset h'')⟩)) id

end Debye.Slits
