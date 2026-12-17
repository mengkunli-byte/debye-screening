import DBGridMix

/-!
# The Onsager integration graph: one arbitrary fixed charge is allowed

There are no disjointness assumptions on charge positions or arrow
targets. Self targets represent boundary factors. Every individual
arrow graph can be integrated with cost one row bound per label.
-/
open Finset Function
noncomputable section
namespace Debye.Onsager
variable {I X : Type*} [DecidableEq I]

def incoming (τ : I → I) (S : Finset I) (i : I) :=
  (S.erase i).filter fun j => τ j = i

theorem eliminable (τ : I → I) (S R : Finset I) (hR : R.card ≤ 1) (hs : S.Nonempty) :
    ∃ i ∈ S, (incoming τ S i).card ≤ 1 ∧ (i ∈ R → S.erase i = ∅) := by
  by_cases h : S.card ≤ 1
  · obtain ⟨i,hi⟩ := hs
    have hn : S.erase i = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hi]; omega)
    exact ⟨i,hi,by simp [incoming,hn],by simp [hn]⟩
  have hc : S.card ≤ (S \ R).card + 1 := by
    have h₁ : S ⊆ S \ R ∪ R := by
      intro i hi
      by_cases hr : i ∈ R <;> simp [hr,hi]
    exact (card_le_card h₁).trans ((card_union_le _ _).trans (Nat.add_le_add_left hR _))
  obtain ⟨i,hi,hin⟩ : ∃ i ∈ S \ R, (incoming τ S i).card ≤ 1 := by
    by_cases h₂ : S.card ≤ 2
    · obtain ⟨i,hi⟩ := (card_pos (s := S \ R)).mp (by omega)
      refine ⟨i,hi,(card_filter_le _ _).trans ?_⟩
      rw [card_erase_of_mem (mem_sdiff.mp hi).1]
      omega
    by_contra! he
    have H : ∑ _i ∈ S \ R, 2 ≤ S.card := calc
      _ ≤ ∑ i ∈ S \ R, #{j ∈ S | τ j = i} := by
        apply sum_le_sum
        intro i hi
        exact (he i hi).trans_le <| card_le_card (filter_subset_filter _ (erase_subset _ _))
      _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at H
    omega
  exact ⟨i,(mem_sdiff.mp hi).1,hin,fun h => ((mem_sdiff.mp hi).2 h).elim⟩

variable [Fintype I] [Fintype X]

/-- Resampling one variable in a finite product measure. -/
def weights (p : I → X → ℝ) (x : I → X) : ℝ := ∏ i, p i (x i)

theorem weights_total (p : I → X → ℝ) (h : ∀ i, ∑ x, p i x = 1) :
    ∑ x, weights p x = 1 := by
  have hh := Finset.prod_univ_sum (fun _ : I => (univ : Finset X)) p
  simp only [h,prod_const_one,Fintype.piFinset_univ] at hh
  exact hh.symm

def swapAt (i : I) : ((I → X) × X) ≃ ((I → X) × X) where
  toFun a := (update a.1 i a.2, a.1 i)
  invFun a := (update a.1 i a.2, a.1 i)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

omit [Fintype X] in
lemma swapAt_preserves (p : I → X → ℝ) (i : I) (x : I → X) (y : X) :
    weights p (update x i y) * p i (x i) = weights p x * p i y := by
  unfold weights
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => p j (x j)) (mem_univ i),
    update_self]
  rw [prod_congr (s₁ := univ.erase i) (s₂ := univ.erase i) (g := fun j => p j (x j))
    (f := fun j => p j (update x i y j)) rfl
    (fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])]
  ring

theorem resample (p : I → X → ℝ) (h : ∀ i, ∑ x, p i x = 1) (i : I) (F : (I → X) → ℝ) :
    ∑ x, weights p x * F x = ∑ x, weights p x * ∑ y, p i y * F (update x i y) := by
  let f (v : (I → X) × X) := weights p v.1 * p i v.2 * F v.1
  have H := Equiv.sum_comp (swapAt i) f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at H
  simp only [f,swapAt, Equiv.coe_fn_mk, swapAt_preserves] at H
  simpa only [mul_assoc, ← mul_sum, ← sum_mul, h,one_mul] using H.symm

end Debye.Onsager
