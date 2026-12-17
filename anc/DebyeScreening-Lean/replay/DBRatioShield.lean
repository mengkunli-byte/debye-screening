import DBRatioFlag
import DBRatioPointRise
import DBRatioFocusFee

/-! Uniform scale-free Lipschitz and two-sided estimates for both tilted
partition factors on the actual slit domain, including all old pins. -/

open MeasureTheory Finset Real
noncomputable section
namespace Debye.Slits
open Grid Shell Onsager Pins
variable {n m k : ℕ} {A d t M q a g c : ℝ} {b : Wall}
  {I J H : Finset (Site n)} {P : SquareBlock n m} {L : Finset (Fin m)}

variable {N bK Z : ℝ} {ℓ : ℕ}

def factor (d bK M : ℝ) := exp (bK/2) * baseCost d 1 (tax d (81*M))
def budget (d bK M Z : ℝ) (ℓ : ℕ) :=
  ceiling d ((1+d)/2) (factor d bK M) (costR ((1+d)/2) ℓ) (81*Z)
def rate (d bK M Z : ℝ) (ℓ : ℕ) :=
  tiltBill d ((1+d)/2) (factor d bK M) (costR ((1+d)/2) ℓ) (81*Z)

lemma budget_pos (d bK M Z : ℝ) (ℓ : ℕ) : 0 < budget d bK M Z ℓ :=
  zero_lt_one.trans_le (ceiling_one _ _ _ _ _)

lemma rate_nn (h1 : d < 1) (hz : 0 ≤ Z) (bK M : ℝ) (ℓ : ℕ) : 0 ≤ rate d bK M Z ℓ := by
  have hu : (1+d)/2 < 1 := by linarith
  exact tiltBill_nn (by unfold factor baseCost; positivity)
    ((rowCost_pos hu).le.trans (cost_le hu)) (by positivity)

structure Data (d bK M Z N t A : ℝ) (m : ℕ) : Prop where
  pos : 0 < d
  small : d < 1
  unit : 0 < N
  lower : N ≤ m
  upper : (m:ℝ) ≤ 9*N
  mass : 0 ≤ t
  mass_cap : t*N^2 ≤ M
  act : 0 ≤ A
  strength : 0 ≤ Z
  act_cap : A*N^2 ≤ Z * amplitude d bK N⁻¹

variable (u : Data d bK M Z N t A m)
include u

lemma Data.sites : 0 < m := by exact_mod_cast u.unit.trans_le u.lower

lemma Data.big : (m:ℝ)^2 ≤ 81 * N^2 := by
  convert pow_le_pow_left₀ (Nat.cast_nonneg _) u.upper 2 using 1
  ring

lemma Data.quota (h : Covers P L H J) (hL : L.card ≤ ℓ)
    (hG : Admits (ground (box n d A t b) H) J) :
    Quota (normal P A d t b H J) (rims L ((1+d)/2)) d ((1+d)/2) N⁻¹ bK
      (factor d bK M) (costR ((1+d)/2) ℓ) := by
  have hq0 : 0 < (1+d)/2 := by linarith [u.pos]
  have hq1 : (1+d)/2 < 1 := by linarith [u.small]
  have hN := u.unit
  have ht : t * m^2 ≤ 81*M := by
    linarith only [mul_le_mul_of_nonneg_left u.big u.mass,u.mass_cap]
  exact ⟨u.pos,by linarith [u.small],by linarith,inv_pos.mpr hN,
    by unfold factor baseCost; positivity,
    (rowCost_pos hq1).le.trans (cost_le hq1),rows hL hq0.le hq1 u.sites,
    bare_L h 0 bK u.pos hq0 (inv_pos.mpr hN) zero_lt_one
      (by rw [←div_eq_mul_inv,one_le_div hN];exact u.lower) u.mass ht hG⟩

lemma Data.mask (P : SquareBlock n m) (H J : Finset (Site n)) (b : Wall) (i : Site m) :
    |Slits.mask P (ground (box n d A t b) H) J i| ≤
    amplitude d bK N⁻¹ * (81*Z*siteMass i) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast u.sites
  have hm' : |Slits.mask P (ground (box n d A t b) H) J i| ≤ A := by
    simp only [Slits.mask,ground,box]
    split_ifs <;> simp [abs_of_nonneg u.act,u.act]
  refine hm'.trans ?_
  rw [siteMass,←mul_assoc,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left u.big u.act,u.act_cap]

theorem Data.phase (h : Covers P L H J) (hL : L.card ≤ ℓ)
    (hG : Admits (ground (box n d A t b) H) J) (hj : J ⊆ P.points)
    (he : ∀ i∈J,groundedEnds i = 0) :
    PhaseWindow (rim P.points N) (budget d bK M Z ℓ) (rate d bK M Z ℓ)
      (fun x => waveFactor (ground (box n d A t b) H) J
        (extension (ground (box n d A t b) H) J (wipe P.points x))) := by
  let G := ground (box n d A t b) H
  have hY : (sealed A d t b H J).Grounded := ground_grounded _ _ (by rwa [compl_compl])
  have : IsProbabilityMeasure (normal P A d t b H J) := by
    have := (sealed A d t b H J).bare.prob hY
    exact (Measure.isProbabilityMeasure_map_iff (proj_meas P).aemeasurable).mpr this
  simp only [read_wave hG hj]
  exact (u.quota h hL hG).window (mul_nonneg (by norm_num) u.strength)
    (u.mask P H J b) _ (rim_nn u.unit.le P.points) (stencil P G J)
    (stencil_bound u.unit u.lower hG u.mass hj he)

end Debye.Slits
