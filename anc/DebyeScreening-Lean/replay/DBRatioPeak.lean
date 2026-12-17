import DBRatioAnchor
open Finset MeasureTheory
noncomputable section
namespace Debye.Grid.Anchor
open Onsager

variable {n k : ℕ} {d q a z bK : ℝ} {i : Site n}

def peakH (d bK : ℝ) := Real.exp (bK/2)*Shell.baseCost d (1/8) (Shell.margin d)

def scale (d q z bK : ℝ) :=
  2 * (1+|z|) * peakH d bK * (rowCost q+1+10)^(d/q)

structure Peak (i : Site n) (a d q : ℝ) : Prop where
  pos : 0 < d
  margin : d < q
  upper : q < 1
  step : 0 < a
  inner : 1/8 ≤ n*a
  outer : n*a ≤ 1
  walls_le : walls q i ≤ 10

lemma peakH_pos (d bK : ℝ) : 0 < peakH d bK := by
  unfold peakH Shell.baseCost
  positivity

lemma scale_pos (d z bK : ℝ) (hq : q < 1) : 0 < scale d q z bK := by
  have := rowCost_pos hq
  have := peakH_pos d bK
  unfold scale
  positivity

lemma tick_le (z bK d : ℝ) (ha : 0 < a) (hu : n*a ≤ 1) (i : Site n)
    (r : Fin (k+1)) (s : Bool) (x : Site n) :
    |tick (act d z bK a) (amplitude d bK a) i r s x| ≤
      amplitude d bK a * ((1+|z|)*withPeak i r x) := by
  have hv : 0 < amplitude d bK a := by unfold amplitude;positivity
  have hm := mass_nonneg x
  by_cases hr : r = 0
  · simp only [tick,withPeak,hr,↓reduceIte]
    by_cases hx : x = i
    · cases s <;> simp [hx,abs_of_pos hv] <;> nlinarith [mul_nonneg hv.le (abs_nonneg z)]
    simp [hx]
  simp only [tick,withPeak,hr,↓reduceIte,act,abs_div,abs_mul,
    abs_of_pos hv,abs_of_nonneg (sq_nonneg a),abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have hb := area_site ha.le hu x
  simp only [one_pow,one_mul] at hb
  rw [mul_comm (_ * a^2),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hv.le
  nlinarith [mul_le_mul_of_nonneg_left hb (abs_nonneg z),mul_nonneg (abs_nonneg z) hm]

lemma Peak.cost (h : Peak i a d q) (z bK : ℝ) (k : ℕ) :
    costs (normalLaw n d) (act d z bK a) (amplitude d bK a) i k ≤
      coeff (scale d q z bK) (d/q) (k+1) := by
  have hp := h.pos.trans h.margin
  have hn : 0 < n := Fin.pos i.1
  have hr := withPeak_graph (k:=k) i hp.le h.upper hn
  have hb : BareMajorant (normalLaw n d) 0 a d bK (walls q) (kernel q) (peakH d bK) (d/q) :=
    Shell.bare_D 0 bK h.pos hp h.step (by norm_num : (0:ℝ)<1/8) h.inner
  have hh := peakH_pos d bK
  have hs (s : Fin (k+1) → Bool) :
      (∑ j : Fin (k+1) → Site n, |gain (act d z bK a) (amplitude d bK a) i s j| *
        ‖drum s j (normalLaw n d)‖) ≤
      (1+|z|)^(k+1) * peakH d bK ^ (k+1) *
        coeff ((rowCost q+1+10)^(d/q)) (d/q) (k+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (peak_sum i h.pos h.margin h.upper hn h.walls_le) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [gain,Finset.abs_prod,drum_grid s j a]
    apply (mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun r _ => tick_le z bK d h.step h.outer i r (s r) (j r))) (norm_nonneg _)).trans
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    rw [mul_comm (amplitude _ _ _ ^ _),mul_assoc]
    apply (mul_le_mul_of_nonneg_left (hb s j) (mul_nonneg (by positivity)
      (prod_nonneg (fun r _ => hr.nn r _)))).trans_eq
    unfold weights peakH
    ring
  apply (sum_le_sum (s:=univ) (fun s _ => hs s)).trans
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp only [coeff,scale,mul_pow]
  exact le_of_eq (by ring)

end Debye.Grid.Anchor
