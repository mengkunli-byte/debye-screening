import DBRatioLedger
import DBRatioSignOrder

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Slits
open Grid Pins

variable {n N ℓ : ℕ} {d A t bK M Z V : ℝ} {b : Wall} {H X J U : Finset (Site n)}
   {c i j : Site n} {Q : Vessel (Site n)} {B D : RealBox (Site n)}


structure Config (N : ℕ) (d bK M Z t A : ℝ) : Prop where
  pos : 0 < d
  small : d < 1
  unit : 0 < N
  mass : 0 ≤ t
  mass_cap : t*(N:ℝ)^2 ≤ M
  act : 0 ≤ A
  strength : 0 ≤ Z
  act_cap : A*(N:ℝ)^2 ≤ Z * amplitude d bK (N:ℝ)⁻¹

structure Ready (B : RealBox (Site n)) (H U X : Finset (Site n)) (c : Site n)
    (N ℓ : ℕ) (d V t A : ℝ) (b : Wall) : Prop where
  xl : 5*N ≤ c.1.val
  xr : c.1.val+5*N < n
  yl : 5*N ≤ c.2.val
  yr : c.2.val+5*N < n
  pins : ∀ i∈X,rangeOf c i ≤ N
  lines : ∃ L T : Finset ℕ,L.card + T.card ≤ ℓ ∧
    ∀ i∈U,rangeOf c i ≤ 4*N → i.1.val∈L ∨ i.2.val∈T
  focus : Focus B (box n d A t b) (region c (4*N))
  chi : (∫ x,(∑ i∈region c (4*N),wipe H x i)^2 ∂(ground B H).law) ≤ (V-81)*(N:ℝ)^4

lemma allow_out (c i : Site n) (N : ℕ) (D : ℝ) (h : 6*N < rangeOf c i) :
    allow c N D i = 0 := by simp [allow,not_le.mpr h]

lemma allow_le (c i : Site n) (N : ℕ) {D : ℝ} (h : 0 ≤ D) :
    allow c N D i ≤ D := by unfold allow; split <;> first | exact h | exact le_rfl

lemma allow_support (c : Site n) (N : ℕ) (D : ℝ) :
    Function.support (allow c N D) ⊆ (region c (6*N) : Set (Site n)) := by
  intro i hi
  exact in_region.mpr (le_of_not_gt fun h => hi (allow_out c i N D h))

def bank {ξ : Type} [Fintype ξ] (X : ξ → Finset (Site n)) := univ.biUnion X

def invoice {ξ : Type} [Fintype ξ] (f : ξ → Site n) (N : ℕ) (C : ℝ)
    (i : Site n) := ∑ j,allow (f j) N C i

end Debye.Slits
