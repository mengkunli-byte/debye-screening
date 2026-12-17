import DBSubWalk

open Finset
noncomputable section
namespace Debye.Walk

lemma sum_bound {f : ℤ → ℤ → ℝ} {S : Finset ℤ}
    (h : ∀ x y,0 ≤ f x y) (hs : ∀ x y,x ∉ S ∨ y ∉ S → f x y = 0)
    (m : ℕ) (x y : ℤ) :
    (∑ i ∈ range (m+1),∑ j ∈ range (m+1),f (x+i+j-m) (y+i-j)) ≤
      ∑ i ∈ S,∑ j ∈ S,f i j := by
  let A := range (m+1) ×ˢ range (m+1)
  let E := S ×ˢ S
  let p := fun (z : ℕ × ℕ) => (x+z.1+z.2-m,y+z.1-z.2)
  let F := fun (z : ℤ × ℤ) => f z.1 z.2
  have hp : Set.InjOn p (A : Set (ℕ × ℕ)) := by
    rintro ⟨i,j⟩ _ ⟨u,v⟩ _ he
    dsimp [p] at he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    congr 1 <;> omega
  have hi : (∑ z ∈ A.image p, F z) ≤ ∑ z ∈ E,F z := by
    have ht : (∑ z ∈ A.image p ∪ E,F z) = ∑ z ∈ E,F z := by
      symm
      apply sum_subset subset_union_right
      rintro ⟨i,j⟩ _ he
      apply hs
      simp only [E,mem_product] at he
      tauto
    rw [← ht]
    exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => h _ _)
  rw [sum_image hp] at hi
  simpa only [A,E,Finset.sum_product,F,p] using hi

lemma upper {f : ℤ → ℤ → ℝ} {S : Finset ℤ}
    (h : ∀ x y,0 ≤ f x y) (hs : ∀ x y,x ∉ S ∨ y ∉ S → f x y = 0)
    (n : ℕ) (x y : ℤ) :
    ((n:ℝ)+1) * heat f (2*n) x y ≤ ∑ i ∈ S,∑ j ∈ S,f i j := by
  have hpt (i j : ℕ) : ((n:ℝ)+1) * (((2*n).choose i : ℝ) * ((2*n).choose j : ℝ))
       ≤ (4:ℝ)^(2*n) :=
    (mul_le_mul_of_nonneg_left (show (((2*n).choose i : ℝ) * ((2*n).choose j : ℝ))
      ≤ (n.centralBinom:ℝ)^2 from by
        rw [sq]; exact mul_le_mul (by exact_mod_cast Nat.choose_le_centralBinom i n)
          (by exact_mod_cast Nat.choose_le_centralBinom j n) (by positivity) (by positivity))
      (by positivity)).trans (centre n)
  apply le_trans _ (sum_bound h hs (2*n) x y)
  rw [heat,← mul_div_assoc,div_le_iff₀ (by positivity)]
  unfold numerator bin
  simp only [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [←mul_assoc _ _ (f _ _),←mul_assoc _ _ (f _ _),mul_comm (f _ _)]
  exact mul_le_mul_of_nonneg_right (hpt i j) (h _ _)

end Debye.Walk
