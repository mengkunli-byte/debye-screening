import DBOnRows
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Sharp lattice logarithmic energy estimate: summing square shells

Counting signs and both coordinate orders overcounts axes and corners by
a summable error only. The leading constant is exactly 2π. -/
open Finset Real
noncomputable section
namespace Debye.Shell
open Grid
variable {k R n : ℕ}

theorem quarter (hk : 0 < k) :
    ∑ j ∈ range (k+1), 1 / ((k:ℝ)^2 + (j:ℝ)^2) ≤
      π / (4*(k:ℝ)) + 1/(k:ℝ)^2 := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  let F (x : ℝ) := 1 / (1 + (x/k)^2)
  have hF : AntitoneOn F (Set.Icc 0 (0+k:ℝ)) := by
    intro x hx y _ hxy
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add le_rfl (pow_le_pow_left₀ (div_nonneg hx.1 hp.le)
       (div_le_div_of_nonneg_right hxy hp.le) _)
  have H := hF.sum_le_integral
  simp only [zero_add,F] at H
  have he := intervalIntegral.integral_comp_div (a:=0) (b:=k)
    (fun x : ℝ => 1 / (1+x^2)) hp.ne'
  rw [zero_div,div_self hp.ne', integral_one_div_one_add_sq, arctan_one,
    arctan_zero,sub_zero, smul_eq_mul] at he
  rw [he] at H
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),add_zero]
  apply add_le_add_left
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [mul_sum]
  have ht (i : ℕ) :
      (k:ℝ)^2 * (1/((k:ℝ)^2 + ((↑(i+1:ℕ)):ℝ)^2)) = 1 / (1 + (((i+1:ℕ):ℝ)/k)^2) := by
    field_simp
  simp_rw [ht]
  exact H.trans_eq (by field_simp)

def price (k j : ℕ) : ℝ :=
  1 / ((k:ℝ)^2 + (j:ℝ)^2) + 160 / (k:ℝ)^3

lemma price_nonneg (k j : ℕ) : 0 ≤ price k j := by unfold price; positivity

theorem shell_price (hk : 0 < k) :
    ∑ j ∈ range (k+1), 8 * price k j ≤ 2*π/(k:ℝ) + 3000/(k:ℝ)^2 := by
  have hp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ht : 0 < (k:ℝ) := by linarith
  simp only [price,← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one]
  apply (mul_le_mul_of_nonneg_left (add_le_add_left (quarter hk) _) (by norm_num :
    (0:ℝ) ≤ 8)).trans
  field_simp
  linarith

theorem harmonic_step (hk : 0 < k) :
    1 / ((k+1:ℕ):ℝ) ≤ Real.log ((k+1:ℕ):ℝ) - Real.log (k:ℝ) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hp : 0 < ((k+1:ℕ):ℝ) := by positivity
  have hh := Real.log_le_sub_one_of_pos (div_pos hk' hp)
  rw [Real.log_div hk'.ne' hp.ne'] at hh
  have he : 1 - (k:ℝ)/((k+1:ℕ):ℝ) = 1/((k+1:ℕ):ℝ) := by
    push_cast; field_simp; ring
  linarith

theorem error_step (k : ℕ) :
    3000 / ((k+1:ℕ):ℝ)^2 ≤ 6000 / ((k+1:ℕ):ℝ) - 6000 / ((k+2:ℕ):ℝ) := by
  push_cast
  field_simp
  linarith [(Nat.cast_nonneg (α:=ℝ) k)]

theorem all_shells (hR : 0 < R) :
    ∑ i ∈ range R, ∑ j ∈ range (i+2), 8 * price (i+1) j ≤ 2*π*Real.log R + 7000 := by
  suffices ∑ i ∈ range R, ∑ j ∈ range (i+2), 8 * price (i+1) j ≤
      2*π*Real.log R + 7000 - 6000 / ((R+1:ℕ):ℝ) from
    this.trans (sub_le_self _ (by positivity))
  induction R, hR using Nat.le_induction with
  | base =>
    rw [sum_range_one]
    have h := shell_price (k:=1) (by decide)
    norm_num at h ⊢
    linarith [Real.pi_lt_four]
  | succ k hk ih =>
    rw [sum_range_succ]
    apply (add_le_add ih (shell_price (k:=k+1) (by omega))).trans
    have hh := mul_le_mul_of_nonneg_left (harmonic_step hk) (by positivity :
      (0:ℝ) ≤ 2 * π)
    rw [← mul_div_assoc,mul_one] at hh
    linarith [error_step k]

def xgap (x y : Site n) := Nat.dist x.1.val y.1.val
def ygap (x y : Site n) := Nat.dist x.2.val y.2.val
def radius (x y : Site n) := max (xgap x y) (ygap x y)
def low (x y : Site n) := min (xgap x y) (ygap x y)

lemma low_le (x y : Site n) : low x y ≤ radius x y :=
  min_le_max

lemma rad_symm (x y : Site n) : radius x y = radius y x := by
  simp only [radius,xgap,ygap]
  rw [Nat.dist_comm x.1.val y.1.val,Nat.dist_comm x.2.val y.2.val]

def gridPair (x : Site n) (k j : ℕ) :=
  (univ.filter fun y : Fin n => Nat.dist x.1.val y.val = k) ×ˢ
    (univ.filter fun y : Fin n => Nat.dist x.2.val y.val = j)

lemma pair_card (x : Site n) (k j : ℕ) : (gridPair x k j).card ≤ 4 := by
  rw [gridPair,card_product]
  exact Nat.mul_le_mul (Onsager.fiber_card _ _ _) (Onsager.fiber_card _ _ _)

theorem ring_card (x : Site n) (k j : ℕ) :
    #{y : Site n | radius x y = k ∧ low x y = j} ≤ 8 := by
  have hh : (univ.filter fun y : Site n => radius x y = k ∧ low x y = j) ⊆
      gridPair x k j ∪ gridPair x j k := by
    intro y hy
    have hh := (mem_filter.mp hy).2
    unfold radius low xgap ygap at hh
    simp only [mem_union,gridPair,mem_product,mem_filter,mem_univ,true_and]
    omega
  exact (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add (pair_card _ _ _) (pair_card _ _ _)))

def toll (x y : Site n) (R : ℕ) :=
  if 0 < radius x y ∧ radius x y ≤ R then price (radius x y) (low x y) else 0

theorem toll_nonneg (x y : Site n) (R : ℕ) : 0 ≤ toll x y R := by
  unfold toll
  split
  · exact price_nonneg _ _
  · exact le_rfl

theorem cube_price (hR : 0 < R) (x : Site n) :
    (∑ y, toll x y R) ≤ 2*π*Real.log R + 7000 := by
  let S := univ.filter fun y => 0 < radius x y ∧ radius x y ≤ R
  have h (y : Site n) (hy : y ∈ S) : radius x y - 1 ∈ range R := by
    have := (mem_filter.mp hy).2
    rw [mem_range]
    omega
  simp only [toll, ← sum_filter]
  rw [← sum_fiberwise_of_maps_to h]
  apply le_trans _ (all_shells hR)
  apply sum_le_sum
  intro i _
  let s := S.filter fun y => radius x y - 1 = i
  have hs (y : Site n) (hy : y ∈ s) : radius x y = i + 1 := by
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    have := (mem_filter.mp hy).2
    omega
  have hl (y : Site n) (hy : y ∈ s) : low x y ∈ range (i+2) := by
    rw [mem_range]
    have := hs y hy
    have := low_le x y
    omega
  rw [← sum_fiberwise_of_maps_to hl]
  apply sum_le_sum
  intro j _
  let E := s.filter fun y => low x y = j
  have he (y : Site n) (hy : y ∈ E) : radius x y = i+1 ∧ low x y = j :=
    ⟨hs _ (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have ht : E.card ≤ 8 := (card_le_card
    (show E ⊆ (univ.filter fun y : Site n => radius x y = i+1 ∧ low x y = j)
      from fun y hy => mem_filter.mpr ⟨mem_univ _, he _ hy⟩)).trans (ring_card _ _ _)
  have hh (y : Site n) (hy : y ∈ E) :
      price (radius x y) (low x y) = price (i+1) j := by rw [(he y hy).1,(he y hy).2]
  rw [sum_congr rfl hh, sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (price_nonneg _ _)

end Debye.Shell
