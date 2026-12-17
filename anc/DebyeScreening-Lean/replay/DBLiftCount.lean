import DBLiftStable

/-! Count lattice-animal witnesses to a defect around a fixed site.
No independence hypothesis on these witnesses is used. -/
noncomputable section
open Finset
open scoped Classical
namespace Debye.Lift
open Grid Cross
variable {m : ℕ}

lemma linear_power (j : ℕ) : 4*j+1 ≤ 5^j := by
  induction j with
  | zero => norm_num
  | succ j hj => rw [pow_succ]; omega

lemma candidate_count (i : Site m) (j : ℕ) :
    ((candidates i).filter (fun C => C.card = j)).card ≤ 2025^j := by
  let X (x : ℕ) := Icc (x-2*j) (x+2*j)
  let E := (X (cell i).1) ×ˢ (X (cell i).2)
  have hX (x : ℕ) : (X x).card ≤ 5^j := by
    apply le_trans _ (linear_power j)
    simp only [X,Nat.card_Icc]
    omega
  have hE : E.card ≤ 25^j := by
    rw [show (25:ℕ) = 5*5 by decide,mul_pow]
    unfold E
    rw [card_product]
    exact Nat.mul_le_mul (hX _) (hX _)
  refine le_trans (rooted_count (E:=E) (l:=j) ?_) ?_
  · intro C hc
    obtain ⟨hc,hj⟩ := mem_filter.mp hc
    obtain ⟨ha,hn⟩ := mem_filter.mp hc
    obtain ⟨_,⟨x,hx⟩,ht⟩ := mem_animals.mp ha
    have hh := hn x hx
    refine ⟨ht,hj,x,?_,hx⟩
    simp only [E,X,mem_product,mem_Icc]
    unfold Near at hh
    omega
  · rw [show (2025:ℕ) = 25*81 by decide,mul_pow]
    exact Nat.mul_le_mul_right _ hE

lemma candidate_sum (i : Site m) {a : ℝ} (ha : 5000 ≤ a) :
    ∑ C ∈ candidates i, Real.exp (-a*C.card) ≤ 2 := by
  let n := (allCells m).card+1
  have hc : ∀ C ∈ candidates i, C.card ∈ range n := by
    intro C h
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card
      (mem_animals.mp (mem_filter.mp h).1).1))
  rw [←sum_fiberwise_of_maps_to hc]
  have hs : (2025:ℝ)*Real.exp (-a) ≤ 1/2 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos a)]
    linarith [Real.add_one_le_exp a]
  have ht : ∑ j ∈ range n, ((1:ℝ)/2)^j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
    have hnn : 0 ≤ ((1:ℝ)/2)^n := by positivity
    norm_num
    linarith
  refine le_trans (sum_le_sum ?_) ht
  intro j _
  let A := (candidates i).filter (fun C => C.card = j)
  have hb : ∑ C ∈ A, Real.exp (-a*C.card) = A.card * (Real.exp (-a))^j := by
    rw [←Real.exp_nat_mul,←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl (fun C hC => by rw [(mem_filter.mp hC).2,mul_comm])
  rw [hb]
  have hq : (A.card:ℝ) ≤ 2025^j := by exact_mod_cast candidate_count i j
  refine le_trans (mul_le_mul_of_nonneg_right hq (by positivity)) ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) hs j

end Debye.Lift
