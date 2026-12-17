import DBRatioScale

/-! # The terminal (whole-square) Poincaré estimate
One grounded face is enough. There is no continuum extension and
the constant is valid down to side one. -/
open Finset
noncomputable section
namespace Debye.Grid
open Shell
variable {n k : ℕ} (x : Heights n)

def faceCost := ∑ i, (groundedEnds i : ℝ)*(x i)^2

lemma faceCost_nn : 0 ≤ faceCost x := sum_nonneg fun _ _ => by positivity

theorem dir_q (d A : ℝ) :
    (box n d A 0 .D).q x = stiffness d * (faceCost x + grad x) := by
  simp only [RealBox.q,box,ite_true,zero_add,faceCost,grad,diffCost,mul_add,mul_sum,mul_assoc]

lemma ground_first (hn : 0 < n) :
    (∑ j : Fin n,x (⟨0,hn⟩,j)^2) ≤ faceCost x := by
  let F (j : Fin n) : Site n := (⟨0,hn⟩,j)
  have hi : Function.Injective F := fun _ _ h => congrArg Prod.snd h
  let w (i : Site n) := (groundedEnds i : ℝ)*(x i)^2
  have hh := sum_le_sum_of_subset_of_nonneg (f:=w)
    (subset_univ (univ.image F)) (fun _ _ _ => by unfold w; positivity)
  rw [sum_image hi.injOn] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro j _
  change (x (F j))^2 ≤ _
  apply le_mul_of_one_le_left (sq_nonneg _)
  exact_mod_cast (show 1 ≤ groundedEnds (F j) by
    simp only [F,groundedEnds,ite_true]; omega)

theorem wall_poincare (hn : 0 < n) :
    ∑ i,x i ^ 2 ≤ 2*(n:ℝ)^2*(faceCost x + grad x) := by
  let a : Fin n := ⟨0,hn⟩
  have hs (j i : Fin n) :
      x (i,j)^2 ≤ 2*(x (a,j)^2 + (n:ℝ)*budget x Prod.snd j) := by
    nlinarith only [row_grad x j i a,sq_nonneg (x (i,j)-2*x (a,j))]
  rw [Fintype.sum_prod_type_right]
  refine (sum_le_sum fun j _ => sum_le_sum (fun i _ => hs j i)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,
    sum_add_distrib,budget_sum]
  have ht : (n:ℝ)*(∑ j,x (a,j)^2) ≤ (n:ℝ)^2 * faceCost x := by
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact mul_le_mul (by nlinarith) (ground_first x hn) (sum_nonneg fun _ _ => sq_nonneg _)
      (sq_nonneg _)
  linarith only [ht]

lemma stiffness_pos {d : ℝ} (hd : 0 < d) : 0 < stiffness d := by unfold stiffness; positivity

theorem wall_source (P : SquareBlock n k) (hk : 0 < k) (ht : n ≤ 16*k) :
    fieldSum P.vec x ^ 2 ≤ 4096 * (faceCost x + grad x) := by
  apply (sum_mul_sq_le_sq_mul_sq univ P.vec x).trans
  rw [P.norm_vec]
  apply (mul_le_mul_of_nonneg_left (wall_poincare x (hk.trans_le P.le)) (by positivity :
    0 ≤ ((k:ℝ)^2)⁻¹)).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (faceCost_nn x) (grad_nonneg x))
  have ht' : (n:ℝ) ≤ 16*k := by exact_mod_cast ht
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]
  nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) ht' 2,sq_nonneg (k:ℝ)]

theorem dir_proxy (f : Heights n) {d : ℝ} (hd : 0 < d) (A : ℝ)
    (hc : fieldSum f x ^ 2 ≤ 4096 * (faceCost x + grad x)) :
    fieldSum f x ^ 2 ≤ (4096 / stiffness d) * (box n d A 0 .D).q x := by
  rw [dir_q,←mul_assoc,div_mul_cancel₀ _ (stiffness_pos hd).ne']
  exact hc

end Debye.Grid
