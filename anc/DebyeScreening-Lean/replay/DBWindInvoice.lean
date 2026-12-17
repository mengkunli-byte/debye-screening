import DBWindTheorem
import DBPinInvoice

/-! From a real two-trace insertion ledger in the periodic normalization
to the original real-law product comparison, with no absolute height
test on the Neumann measure. -/
open MeasureTheory Finset Filter
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid Pins

def FreeBand (R : ℕ) (I O : Finset (Site (side R))) : Prop :=
  ∃ h o,4*R<h ∧ h<o ∧ o≤16*R ∧ I=ringFence R h ∧ O=ringFence R o

def FreeCost (β z bK K : ℝ) : Prop :=
  ∀ᶠ s in (atTop : Filter ℕ), ∀ᶠ N in (atTop : Filter ℕ),
    ∃ (hd : 0 < β) (ha : 0 ≤ act β z bK (mesh N)),
    Nonempty (Invoice (periodBox (centerPin (s*N)) hd ha) (FreeBand (s*N)) K)

theorem FreeCost.compare {β z bK K : ℝ} (h : FreeCost β z bK K) :
    PotCompare β z bK (Room.price β K) := by
  filter_upwards [h] with s hs
  refine Eventually.of_forall fun Q => ?_
  filter_upwards [hs] with N hn
  obtain ⟨hd,ha,⟨p⟩⟩ := hn
  obtain ⟨_,_,⟨_,_,h₁,h₂,h₃,rfl,rfl⟩,hh⟩ := p.obtain_pair
  intro H
  exact H.priced hd ha h₁ h₂ h₃ hh

end Debye.Cross
