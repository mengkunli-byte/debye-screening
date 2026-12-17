import DBOracleInset
/-! Fold terminal strips back by one block. The estimate is uniform in
the coarse box size, including a single block. -/
open Finset
noncomputable section
namespace Debye.Grid
open Shell

variable {n k m r : ℕ}
structure Strip (n k m : ℕ) : Prop where
  one : n ≤ k
  fit : k ≤ m
  last : m ≤ k+n

def back (h : Strip n k m) (i : Fin m) : Fin k :=
  ⟨if i.val < k then i.val else i.val - n,by
    have := h.one; have := h.last; split <;> omega⟩

def returns (h : Strip n k m) (i : Site m) := (back h i.1,back h i.2)
def landed (h : Strip n k m) (i : Fin m) := Fin.castLE h.fit (back h i)

lemma back_sum (h : Strip n k m) (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f (back h i)) ≤ 2 * ∑ i, f i := by
  let s := univ.filter (fun i : Fin m => i.val < k)
  have hb (t : Finset (Fin m)) (ht : Set.InjOn (back h) ↑t) :
      ∑ i ∈ t, f (back h i) ≤ ∑ i, f i := by
    rw [←sum_image ht]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin m => i.val < k),two_mul]
  refine add_le_add (hb _ ?_) (hb _ ?_)
  · intro i hi j hj he
    have := congrArg Fin.val he
    simp [back,(mem_filter.mp hi).2,(mem_filter.mp hj).2] at this
    exact Fin.ext this
  · intro i hi j hj he
    have := congrArg Fin.val he
    simp [back,(mem_filter.mp hi).2,(mem_filter.mp hj).2] at this
    have := h.one; have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2
    exact Fin.ext (by omega)

lemma returns_sum (h : Strip n k m) (f : Site k → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f (returns h i)) ≤ 4 * ∑ i, f i := by
  simp only [Fintype.sum_prod_type,returns]
  refine le_trans (sum_le_sum (fun i _ =>
    back_sum h (fun j => f (back h i,j)) (fun j => hf _))) ?_
  rw [← mul_sum,show (4:ℝ) = 2 * 2 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left (back_sum h _ (fun i => sum_nonneg (fun j _ => hf _)))
    (by norm_num)

lemma landed_sum (h : Strip n k m) (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f (landed h i)) ≤ 2 * ∑ i, f i := by
  refine le_trans (back_sum h (f ∘ Fin.castLE h.fit) (fun i => hf _)) ?_
  simp only [Function.comp_apply]
  rw [←sum_image (Fin.castLE_injective h.fit).injOn]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)) (by norm_num)

lemma short_grad (x : Heights n) (s : Finset (Site n × Site n)) (p : ℕ → Site n)
    (i j : ℕ) (hij : i ≤ j) 
    (hm : ∀ k, i ≤ k → k < j → (p k,p (k+1)) ∈ s)
    (hi : Set.InjOn p ↑(Ico i j)) :
    (x (p i) - x (p j))^2 ≤ ((j-i:ℕ):ℝ) * ∑ e ∈ s, diffCost x e := by
  let F (k : ℕ) := (p k,p (k+1))
  have hb := cost_inj (t := Ico i j) x F (s := s)
    (fun k hk => hm k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
    (fun _ hu _ hv he => hi hu hv (congrArg Prod.fst he))
  have ht : (∑ k ∈ Ico i j, (x (p k) - x (p (k+1)))) = x (p i) - x (p j) := by
    simpa only [neg_sub_neg] using sum_Ico_sub (fun k => -x (p k)) hij
  rw [← ht]
  refine (sum_range_cs _ _).trans ?_
  rw [Nat.card_Ico]
  exact mul_le_mul_of_nonneg_left hb (by positivity)


lemma differ_grad (x : Heights n) (s : Finset (Site n × Site n))
    (p : Fin n → Site n) (hp : Function.Injective p)
    (hm : ∀ i j : Fin n, i.val+1=j.val → (p i,p j) ∈ s) (i j : Fin n) (hij : i.val ≤ j.val) :
    (x (p i) - x (p j))^2 ≤ ((j.val-i.val:ℕ):ℝ) * ∑ e ∈ s, diffCost x e := by
  let q (k : ℕ) := if h : k < n then p ⟨k,h⟩ else p i
  have he : ∀ k : Fin n, q k.val = p k := by intro k; simp [q]
  rw [← he i, ← he j]
  refine short_grad x s q i.val j.val hij ?_ ?_
  · intro k _ hk
    simp only [q,dite_eq_left (show k < n by omega),dite_eq_left (show k+1 < n by omega)]
    exact hm _ _ rfl
  · intro a ha b hb hab
    have ha' := (mem_Ico.mp ha).2.trans j.isLt
    have hb' := (mem_Ico.mp hb).2.trans j.isLt
    simp only [q,dite_eq_left ha',dite_eq_left hb'] at hab
    exact congrArg Fin.val (hp hab)


lemma slide_line (h : Strip n k m) (x : Heights m) (s : Finset (Site m × Site m))
    (p : Fin m → Site m) (hp : Function.Injective p)
    (hm : ∀ i j : Fin m, i.val+1=j.val → (p i,p j) ∈ s) :
    (∑ i, (x (p i)-x (p (landed h i)))^2) ≤ (n:ℝ)^2 * ∑ e ∈ s, diffCost x e := by
  let t := univ.filter (fun i : Fin m => k ≤ i.val)
  have hcard : t.card ≤ n := by
    have hi : Set.InjOn (@Fin.val m) (↑t : Set (Fin m)) := Fin.val_injective.injOn
    have ht : t.image Fin.val ⊆ Ico k m := by
      rw [image_subset_iff]
      exact fun i hi => mem_Ico.mpr ⟨(mem_filter.mp hi).2,i.isLt⟩
    have := card_le_card ht
    rw [card_image_of_injOn hi,Nat.card_Ico] at this
    have := h.last; omega
  rw [←sum_subset (subset_univ t) (by
    intro i _ hi
    have ht : i.val < k := by simpa [t] using hi
    rw [show landed h i = i from Fin.ext (ite_eq_left ht)]
    simp)]
  let E := ∑ e ∈ s, diffCost x e
  have he : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (b := ∑ _i ∈ t, (n:ℝ)*E) (sum_le_sum ?_) ?_
  · intro i hi
    have ht := not_lt.mpr (mem_filter.mp hi).2
    have hr : (landed h i).val = i.val-n := ite_eq_right ht
    rw [sub_sq_comm]
    refine (differ_grad x s p hp hm (landed h i) i (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) he
  · rw [sum_const,nsmul_eq_mul,←mul_assoc,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hcard) (by positivity)) he

lemma slide (h : Strip n k m) (x : Heights m) :
    (∑ i, (x i - crop h.fit x (returns h i))^2) ≤ 6*n^2*grad x := by
  have hor : (∑ i : Site m, (x i - x (landed h i.1,i.2))^2) ≤ n^2 * grad x := by
    rw [Fintype.sum_prod_type_right, ←budget_sum x Prod.snd, mul_sum]
    refine sum_le_sum fun j _ => slide_line h x _ (fun i => (i,j))
      (fun _ _ he => congrArg Prod.fst he) (fun a b hab =>
        mem_filter.mpr ⟨(mem_bonds _).2 (Or.inl ⟨hab,rfl⟩),rfl⟩)
  have ver : (∑ i : Site m, (x (landed h i.1,i.2) - crop h.fit x (returns h i))^2) ≤
      2*(n^2 * grad x) := by
    rw [Fintype.sum_prod_type,←budget_sum x Prod.fst,mul_sum]
    refine le_trans ?_ (landed_sum h (fun j => (n:ℝ)^2 * budget x Prod.fst j)
      (fun i => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)))
    refine sum_le_sum fun j _ => slide_line h x _ (fun i => (landed h j,i))
      (fun _ _ he => congrArg Prod.snd he) (fun a b hab =>
        mem_filter.mpr ⟨(mem_bonds _).2 (Or.inr ⟨rfl,hab⟩),rfl⟩)
  refine le_trans (sum_le_sum fun i _ => show (x i - crop h.fit x (returns h i))^2 ≤
    2 * (x i-x (landed h i.1,i.2))^2 +
    2 * (x (landed h i.1,i.2)-crop h.fit x (returns h i))^2 by
      nlinarith only [sq_nonneg (x i + crop h.fit x (returns h i) - 2*x (landed h i.1,i.2))]) ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  linarith only [hor,ver]

end Debye.Grid

