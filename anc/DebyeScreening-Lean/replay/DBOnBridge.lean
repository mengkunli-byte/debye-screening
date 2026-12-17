import DBOnCombined
open Finset Real
noncomputable section
namespace Debye.Shell
open Grid Onsager

variable {n k : ℕ} {v d q a g c : ℝ}
lemma pow_prod {I : Type*} [Fintype I] (f : I → ℝ) (hf : ∀ i, 0 ≤ f i)
    (b : ℝ) : (∏ i, (f i)^b) = (∏ i, f i)^b := by
  classical
  suffices ∀ s : Finset I, (∏ i ∈ s, (f i)^b) = (∏ i ∈ s, f i)^b from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,ih,Real.mul_rpow (hf i) (prod_nonneg (fun j _ => hf j))]

def baseCost (d aMin g : ℝ) := Real.exp g * (16 / aMin)^d

theorem one_piece (x : Fin k → Site n) (i : Fin k)
    (hd : 0 < d) (hq : 0 < q) (ha : 0 < a) (hc : 0 < c) (hs : c ≤ n * a) :
    a^(-d) * Real.exp (g-d*log (safe x i)) ≤
      baseCost d c g * (∑ j, arrow (walls q) (kernel q) x i j)^(d/q) := by
  have ht : 0 < (safe x i : ℝ) := by exact_mod_cast safe_pos x i
  have hu : 0 < (near x i : ℝ) + 1 := by positivity
  have hh : (near x i : ℝ) + 1 ≤ 16 * safe x i := by exact_mod_cast near_safe x i
  have hl : (a * (safe x i:ℝ))⁻¹ ≤ (16 / c) * ((n:ℝ) / ((near x i:ℝ)+1)) := by
    rw [div_mul_div_comm, inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_trans _ (show c * ((near x i:ℝ)+1) ≤ 16 * n * (a * safe x i) from ?_)
    · rw [one_mul]
    linarith [mul_le_mul hs hh hu.le (mul_nonneg (Nat.cast_nonneg n) ha.le)] 
  have hq' := div_nonneg hd.le hq.le
  have hg : 0 ≤ baseCost d c g := by unfold baseCost; positivity
  have hn : 0 ≤ unitPower q n (near x i) := by unfold unitPower; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hn (row_charge hq.le x i) hq') hg)
  have he := Real.rpow_le_rpow (by positivity) hl hd.le
  have hr : (unitPower q n (near x i))^(d/q) =
      ((n:ℝ) / ((near x i:ℝ)+1)) ^ d := by
    rw [unitPower,← Real.rpow_mul (by positivity), mul_div_cancel₀ _ hq.ne']
  rw [hr,baseCost,mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (exp_pos g).le)
  rw [Real.inv_rpow (by positivity), Real.mul_rpow ha.le ht.le,
    Real.rpow_neg ha.le, exp_sub,Real.rpow_def_of_pos ht, mul_comm d (log _)]
  apply le_of_eq
  ring

theorem variance_to_arrows (x : Fin k → Site n)
    (hd : 0 < d) (hq : 0 < q) (ha : 0 < a) (hc : 0 < c) (hs : c ≤ n*a)
    (hv : 2*(d*lengthSum x - g*k) ≤ v) :
    (a^(-d))^k * Real.exp (-v/2) ≤ baseCost d c g ^ k * (majorant (walls q) (kernel q) x)^(d/q) := by
  have hb (i : Fin k) : 0 ≤ ∑ j, arrow (walls q) (kernel q) x i j := by
    apply sum_nonneg
    intro j _
    unfold arrow
    split
    · exact zero_le_one.trans (wall_ge _ _)
    · exact kernel_nonneg _ _ _
  have ht := prod_le_prod₀ (s := univ) (fun i _ => by positivity)
    (fun i _ => one_piece (g:=g) x i hd hq ha hc hs)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,
    Fintype.card_fin,← Real.exp_sum,pow_prod _ hb] at ht
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum]
  unfold lengthSum at hv
  linarith

theorem bare_D (o : Plane) (bK : ℝ) (hd : 0 < d) (hq : 0 < q)
    (ha : 0 < a) (hc : 0 < c) (hs : c ≤ n*a) :
    BareMajorant (box n d 0 0 .D).law o a d bK (walls q) (kernel q)
      (exp (bK/2)*baseCost d c (margin d)) (d/q) := by
  intro k s x
  let B := box n d 0 0 .D
  rw [← show B.bare.law = (box n d 0 0 .D).law from rfl,
    charArray_bare B (grounded n d 0 0 .D hd le_rfl (Or.inl rfl)),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),amplitude,mul_pow,mul_pow,
    mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (variance_to_arrows x hd hq ha hc hs (grounded_variance s x o a d hd))
    (by positivity)

end Debye.Shell
