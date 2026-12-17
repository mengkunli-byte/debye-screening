import DBRatioCluster
import DBRatioRadial

/-! Exact random-cluster expansion conditional on magnitudes, including
zero coordinates, loops and fully pinned spins. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox
open Spin
variable {ι : Type} [Fintype ι] (B : RealBox ι) (S : Finset (ι × ι))

def odds (r : ι → ℝ) (e : ι × ι) := Real.exp (2*B.K*(r e.1*r e.2))-1
def orbitBond (r : ι → ℝ) :=
  ∑ s : Signs ι,B.weight (spin s r) * B.bondProb S (spin s r)
def allClosed (r : ι → ℝ) := B.weight r * B.bondProb ∅ r

omit [Fintype ι] in
lemma odds_nonneg (hk : 0 ≤ B.K) {r : ι → ℝ} (hr : 0 ≤ r) (e : ι × ι) :
    0 ≤ B.odds r e := sub_nonneg.mpr <| Real.one_le_exp_iff.mpr
      (mul_nonneg (by positivity) (mul_nonneg (hr _) (hr _)))

omit [Fintype ι] in
lemma odds_mono (hk : 0 ≤ B.K) {r t : ι → ℝ} (hr : 0 ≤ r) (ht : r ≤ t) (e : ι × ι) :
    B.odds r e ≤ B.odds t e :=
  sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (mul_le_mul (ht _) (ht _) (hr _) ((hr _).trans (ht _))) (by positivity))) le_rfl

omit [Fintype ι] in
lemma open_factor (hs : S ⊆ B.bonds) (x : ι → ℝ) :
    B.bondProb S x = B.bondProb ∅ x * ∏ e ∈ S,(Real.exp (-B.shutLog x e)-1) := by
  simp only [bondProb,prod_empty,sdiff_empty,one_mul]
  rw [← prod_sdiff hs (f:=fun e => Real.exp (B.shutLog x e)),mul_assoc,←prod_mul_distrib]
  rw [mul_comm (∏ e ∈ S, (1 - Real.exp (B.shutLog x e)))]
  congr 1
  exact prod_congr rfl fun e _ => by
    rw [mul_sub,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

lemma allClosed_spin (r : ι → ℝ) (s : Signs ι) : B.allClosed (spin s r) = B.allClosed r := by
  have hc (i) : Real.cos (spin s r i) = Real.cos (r i) := by
    cases hs : s i <;> simp [spin,Spin.val,hs]
  rw [allClosed,allClosed,B.weight_bond _ (empty_subset _),B.weight_bond _ (empty_subset _)]
  simp only [jointLog,phaseSum,hc,closedCross,prod_empty]
  simp [spin,mul_pow,abs_mul]

omit [Fintype ι] in
lemma factor_spin {r : ι → ℝ} (hr : 0 ≤ r) (s : Signs ι) (e : ι × ι) :
    Real.exp (-B.shutLog (spin s r) e)-1 =
      if s e.1 = s e.2 then B.odds r e else 0 := by
  have hp := mul_nonneg (hr e.1) (hr e.2)
  cases h : s e.1 <;> cases k : s e.2 <;>
    simp [shutLog,spin,h,k,Spin.val,odds,abs_of_nonneg hp,abs_neg] <;>
    ring_nf

lemma split_spin {r : ι → ℝ} (hr : 0 ≤ r) (hs : S ⊆ B.bonds) (s : Signs ι) :
    B.weight (spin s r) * B.bondProb S (spin s r) =
      if Legal S s then B.allClosed r * ∏ e ∈ S,B.odds r e else 0 := by
  rw [B.open_factor S hs,←mul_assoc,← allClosed, B.allClosed_spin]
  by_cases h : Legal S s
  · rw [ite_eq_left h]
    congr 1
    exact prod_congr rfl fun e he => by rw [B.factor_spin hr, ite_eq_left (h e he)]
  rw [ite_eq_right h]
  unfold Legal at h
  push Not at h
  obtain ⟨e,he,hh⟩ := h
  rw [prod_eq_zero he (by rw [B.factor_spin hr,ite_eq_right hh]),mul_zero]

lemma orbitBond_eq {r : ι → ℝ} (hr : 0 ≤ r) (hs : S ⊆ B.bonds) :
    B.orbitBond S r = Spin.count S * (B.allClosed r * ∏ e ∈ S,B.odds r e) := by
  unfold orbitBond
  simp_rw [B.split_spin S hr hs]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  unfold Spin.count Colors
  rw [Fintype.card_subtype]

lemma orbitBond_nonneg (h : B.Grounded) (r : ι → ℝ) : 0 ≤ B.orbitBond S r :=
  sum_nonneg fun _ _ => mul_nonneg (B.weight_pos _).le (B.bondProb_pos S h _)

lemma orbitBond_sum (r : ι → ℝ) :
    ∑ S ∈ B.bonds.powerset,B.orbitBond S r = B.orbit r := by
  unfold orbitBond
  rw [sum_comm]
  simp only [← mul_sum,B.bondProd,mul_one,orbit]

end Debye.RealBox
