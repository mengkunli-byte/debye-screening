import DBPinRegional
import DBRatioHistory

/-! Averaged susceptibility for the joint ledger. Use the longer of
the two lists of already inserted traces to forecast the sheet, even
when farther pins have been imposed. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Pool
open RealBox Shell Pins SquareBlock
variable {n k m l R i j : ℕ} {d z bK C A : ℝ} (P : Pool m n k)

def postage (d C : ℝ) := (49:ℝ)^4 * 729 * blockPrice d C + 49^2

lemma postage_pos (hd : 0 < d) (hc : 0 ≤ C) : 0 < postage d C := by
  have := blockPrice_pos hd hc
  unfold postage
  positivity

lemma shipment {D : ℝ} (hD : 0 ≤ D) (hR : 10000 ≤ R) (hl : 0 < l)
    (hk : k=(R/20)^2) (hi : i≤l) (hj : j≤l) :
    (49:ℝ)^4*R^4 * (D*(1/(k:ℝ)+1/(l:ℝ)^6)) + 49^2 * R^2 ≤
      total (49^4 * 729 * D + 49^2) R i j := by
  have ht : (R:ℝ)^2 ≤ 729*k := by
    have hu : (R:ℝ) ≤ 21*((R/20:ℕ):ℝ) := by exact_mod_cast (show R ≤ 21*(R/20) by omega)
    have hv := pow_le_pow_left₀ (by positivity) hu 2
    rw [hk,Nat.cast_pow]
    linarith [sq_nonneg ((R/20:ℕ):ℝ)]
  have hk' : 0 < k := by rw [hk];exact pow_pos (by omega) _
  have ht' : (R:ℝ)^4 * (1/k) ≤ 729*(R:ℝ)^2 := by
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (k:ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (R:ℝ))]
  have hx : 1+(i:ℝ)+j ≤ 3*l := by exact_mod_cast (show 1+i+j ≤ 3*l by omega)
  have hx' : 1/(l:ℝ)^6 ≤ 729/(1+(i:ℝ)+j)^6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    simpa only [mul_pow,show (3:ℝ)^6=729 by norm_num] using pow_le_pow_left₀ (by positivity) hx 6
  have hx'' : 1/(l:ℝ)^6 ≤ 729*(1/(1+(i:ℝ)+j)^6) := by simpa [div_eq_mul_inv] using hx'
  unfold total
  have h₁ : (R:ℝ)^4 * (1/k+1/(l:ℝ)^6) ≤ 729*((R:ℝ)^2+R^4/(1+(i:ℝ)+j)^6) := by
    have hw := mul_le_mul_of_nonneg_left hx'' (by positivity : 0 ≤ (R:ℝ)^4)
    simp only [div_eq_mul_inv] at ht' hw ⊢
    linarith only [ht',hw,sq_nonneg (R:ℝ)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (49:ℝ)^4*D)
  have h₃ : 0 ≤ (R:ℝ)^4/(1+(i:ℝ)+j)^6 := by positivity
  linarith only [h₂,h₃]

def bill (p : Site m) (d z bK C : ℝ) (R : ℕ) (hl : l≤k) (w : Equiv.Perm (Fin k)) :=
  (49:ℝ)^4*R^4 * P.forecast p d z bK C (take hl w) + 49^2 * R^2

theorem bill_avg (p : Site m) (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n)
    (hR : 10000 ≤ R) (hl : 0 < l) (hk : (2*l)^2 ≤ k)
    (hk' : k=(R/20)^2) (hi : i≤l) (hj : j≤l) :
    Av (P.bill p d z bK C R (show l≤k by nlinarith))
      (fun _ => total (postage d C) R i j) := by
  have he := P.forecast_le p hd ha hc h hn hl hk
  have h₁ := shipment (blockPrice_pos hd hc).le hR hl hk' hi hj
  have h₂ := (add_le_add_left (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (49:ℝ)^4*R^4)) ((49:ℝ)^2*R^2)).trans h₁
  have hn : 0 < (Fintype.card (Equiv.Perm (Fin k)):ℝ) := by positivity
  unfold Av
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card _ : ℝ),←div_le_iff₀ hn]
  simp only [bill,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  rw [add_div,mul_div_cancel_left₀ _ hn.ne',mul_div_assoc]
  exact h₂

end Debye.Grid.Pool
