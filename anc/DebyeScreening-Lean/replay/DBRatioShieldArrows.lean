import DBRatioJacket
import DBOnBridge

open Finset Real
noncomputable section
namespace Debye.Slits
open Grid Onsager Shell
variable {n k : ℕ} {q : ℝ}

variable (L : Finset (Fin n)) {v d a g c : ℝ}

theorem one_piece (x : Fin k → Site n) (i : Fin k)
    (hd : 0 < d) (hq : 0 < q) (ha : 0 < a) (hc : 0 < c) (hs : c ≤ n * a) :
    a^(-d) * Real.exp (g-d*log (rad L x i)) ≤
      baseCost d c g * (∑ j, arrow (rims L q) (kernel q) x i j)^(d/q) := by
  have ht : 0 < (rad L x i : ℝ) := by exact_mod_cast rad_pos L x i
  have hu : 0 < (guardDist L x i : ℝ) + 1 := by positivity
  have hh : (guardDist L x i : ℝ) + 1 ≤ 16 * rad L x i := by exact_mod_cast guard_cap L x i
  have hl : (a * (rad L x i:ℝ))⁻¹ ≤ (16 / c) * ((n:ℝ) / ((guardDist L x i:ℝ)+1)) := by
    rw [div_mul_div_comm, inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_trans _ (show c * ((guardDist L x i:ℝ)+1) ≤ 16 * n * (a * rad L x i) from ?_)
    · rw [one_mul]
    linarith [mul_le_mul hs hh hu.le (mul_nonneg (Nat.cast_nonneg n) ha.le)] 
  have hq' := div_nonneg hd.le hq.le
  have hg : 0 ≤ baseCost d c g := by unfold baseCost; positivity
  have hn : 0 ≤ unitPower q n (guardDist L x i) := by unfold unitPower; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hn (guard_charge L x hq.le i) hq') hg)
  have he := Real.rpow_le_rpow (by positivity) hl hd.le
  have hr : (unitPower q n (guardDist L x i))^(d/q) =
      ((n:ℝ) / ((guardDist L x i:ℝ)+1)) ^ d := by
    rw [unitPower,← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hq.ne']
  rw [hr,baseCost,mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (exp_pos g).le)
  rw [Real.inv_rpow (by positivity), Real.mul_rpow ha.le ht.le,
    Real.rpow_neg ha.le, exp_sub,Real.rpow_def_of_pos ht, mul_comm d (log _)]
  apply le_of_eq
  ring

theorem variance_to_arrows (x : Fin k → Site n)
    (hd : 0 < d) (hq : 0 < q) (ha : 0 < a) (hc : 0 < c) (hs : c ≤ n*a)
    (hv : 2*(d*breadth L x - g*k) ≤ v) :
    (a^(-d))^k * Real.exp (-v/2) ≤ baseCost d c g ^ k * (majorant (rims L q) (kernel q) x)^(d/q) := by
  have hb (i : Fin k) : 0 ≤ ∑ j, arrow (rims L q) (kernel q) x i j := by
    apply sum_nonneg
    intro j _
    unfold arrow
    split
    · exact zero_le_one.trans ((wall_ge _ _).trans (walls_le L q _))
    · exact kernel_nonneg _ _ _
  have ht := prod_le_prod₀ (s := univ) (fun i _ => by positivity)
    (fun i _ => one_piece L (g:=g) x i hd hq ha hc hs)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,
    Fintype.card_fin,← Real.exp_sum,pow_prod _ hb] at ht
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum]
  unfold breadth at hv
  linarith

end Debye.Slits
