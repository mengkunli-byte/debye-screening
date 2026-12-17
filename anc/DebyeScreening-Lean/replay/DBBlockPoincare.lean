import DBOnEnergy
import DBRatioNewman

/-! Square-lattice Poincaré and trace constants in the physical normalization. -/
open Finset
noncomputable section
namespace Debye.Grid
open Shell

variable {n : ℕ}

@[simp] lemma site_card (n : ℕ) : Fintype.card (Site n) = n^2 := by
  simp [Site, sq]

def fullMean (x : Heights n) : ℝ := (∑ i, x i) / (n:ℝ)^2

lemma grad_nonneg (x : Heights n) : 0 ≤ grad x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma sum_range_cs {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

lemma cost_inj {α : Type*} {t : Finset α} {s : Finset (Site n × Site n)}
    (x : Heights n) (F : α → Site n × Site n)
    (hm : ∀ i ∈ t, F i ∈ s) (hi : Set.InjOn F ↑t) :
    (∑ i ∈ t, diffCost x (F i)) ≤ ∑ e ∈ s, diffCost x e := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) fun _ _ _ => sq_nonneg _

lemma interval_grad (x : Heights n) (s : Finset (Site n × Site n)) (p : ℕ → Site n)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n)
    (hm : ∀ k, i ≤ k → k < j → (p k,p (k+1)) ∈ s)
    (hi : Set.InjOn p ↑(Ico i j)) :
    (x (p i) - x (p j))^2 ≤ (n:ℝ) * ∑ e ∈ s, diffCost x e := by
  let F (k : ℕ) := (p k,p (k+1))
  have hb := cost_inj (t := Ico i j) x F (s := s)
    (fun k hk => hm k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
    (fun _ hu _ hv he => hi hu hv (congrArg Prod.fst he))
  have ht : (∑ k ∈ Ico i j, (x (p k) - x (p (k+1)))) = x (p i) - x (p j) := by
    simpa only [neg_sub_neg] using sum_Ico_sub (fun k => -x (p k)) hij
  have hc : ((Ico i j).card : ℝ) ≤ n := by
    rw [Nat.card_Ico]
    exact_mod_cast (show j-i ≤ n by omega)
  rw [← ht]
  exact (sum_range_cs _ _).trans (mul_le_mul hc hb
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

lemma line_grad (x : Heights n) (s : Finset (Site n × Site n))
    (p : Fin n → Site n) (hp : Function.Injective p)
    (hm : ∀ i j : Fin n, i.val+1=j.val → (p i,p j) ∈ s) (i j : Fin n) :
    (x (p i) - x (p j))^2 ≤ (n:ℝ) * ∑ e ∈ s, diffCost x e := by
  wlog hij : i.val ≤ j.val generalizing i j
  · rw [sub_sq_comm]
    exact this j i (by omega)
  let q (k : ℕ) := if h : k < n then p ⟨k,h⟩ else p i
  have he : ∀ k : Fin n, q k.val = p k := by intro k; simp [q]
  rw [← he i, ← he j]
  refine interval_grad x s q i.val j.val hij j.isLt.le ?_ ?_
  · intro k _ hk
    simp only [q,dite_eq_left (show k < n by omega),dite_eq_left (show k+1 < n by omega)]
    exact hm _ _ rfl
  · intro a ha b hb hab
    have ha' := (mem_Ico.mp ha).2.trans j.isLt
    have hb' := (mem_Ico.mp hb).2.trans j.isLt
    simp only [q,dite_eq_left ha',dite_eq_left hb'] at hab
    exact congrArg Fin.val (hp hab)

/-- Charge the entire cost of edges starting on this row/column. -/
def budget (x : Heights n) (π : Site n → Fin n) (j : Fin n) : ℝ :=
  ∑ e ∈ (bonds n).filter (fun e => π e.1 = j), diffCost x e

lemma budget_sum (x : Heights n) (π : Site n → Fin n) :
    ∑ j, budget x π j = grad x := by
  unfold budget grad
  exact sum_fiberwise_of_maps_to (s := bonds n) (t := univ)
    (g := fun e => π e.1) (fun _ _ => mem_univ _) (diffCost x)

lemma row_grad (x : Heights n) (r i j : Fin n) :
    (x (i,r) - x (j,r))^2 ≤ (n:ℝ) * budget x Prod.snd r := by
  exact line_grad x _ (fun t => (t,r)) (fun _ _ h => congrArg Prod.fst h)
    (fun a b hab => mem_filter.mpr ⟨(mem_bonds _).2 (Or.inl ⟨hab,rfl⟩),rfl⟩) i j

lemma col_grad (x : Heights n) (r i j : Fin n) :
    (x (r,i) - x (r,j))^2 ≤ (n:ℝ) * budget x Prod.fst r := by
  exact line_grad x _ (fun t => (r,t)) (fun _ _ h => congrArg Prod.snd h)
    (fun a b hab => mem_filter.mpr ⟨(mem_bonds _).2 (Or.inr ⟨rfl,hab⟩),rfl⟩) i j

lemma two_steps (x : Heights n) (i j : Site n) :
    (x i - x j)^2 ≤ 2 * (n:ℝ) * (budget x Prod.snd i.2 + budget x Prod.fst j.1) := by
  rcases i with ⟨i,r⟩
  rcases j with ⟨c,j⟩
  dsimp only
  nlinarith [row_grad x r i c, col_grad x c r j, sq_nonneg (x (i,r) - 2*x (c,r) + x (c,j))]

lemma site_jensen (hn : 0 < n) (x : Heights n) :
    (n:ℝ)^2 * (fullMean x)^2 ≤ ∑ i, x i^2 := by
  have k := sum_range_cs univ x
  rw [card_univ,site_card,Nat.cast_pow] at k
  unfold fullMean
  field_simp
  nlinarith only [k]

lemma mean_diff (hn : 0 < n) (x : Heights n) (y : ℝ) :
    fullMean (fun i => y - x i) = y - fullMean x := by
  unfold fullMean
  rw [sum_sub_distrib,sum_const,card_univ,site_card,nsmul_eq_mul,Nat.cast_pow]
  field_simp

lemma pair_budget (x : Heights n) :
    (∑ i, ∑ j, (x i - x j)^2) ≤ 4 * (n:ℝ)^4 * grad x := by
  refine le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => two_steps x i j))) ?_
  have hr : (∑ i : Site n, budget x Prod.snd i.2) = n * grad x := by
    simp [Fintype.sum_prod_type, budget_sum]
  have hc : (∑ j : Site n, budget x Prod.fst j.1) = n * grad x := by
    simp [Fintype.sum_prod_type_right, budget_sum]
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
    site_card, Nat.cast_pow, hr, hc, ← mul_sum]
  exact le_of_eq (by ring)

lemma cell_poincare (hn : 0 < n) (x : Heights n) :
    (∑ i, (x i - fullMean x)^2) ≤ 4 * (n:ℝ)^2 * grad x := by
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  rw [mul_sum]
  have hj (i : Site n) : (n:ℝ)^2 * (x i-fullMean x)^2 ≤ ∑ j, (x i-x j)^2 := by
    rw [← mean_diff hn x]
    exact site_jensen hn _
  exact (sum_le_sum fun i _ => hj i).trans ((pair_budget x).trans (le_of_eq (by ring)))

theorem neutral_bound (hn : 0 < n) (f : Heights n) (hf : ∑ i, f i = 0) (x : Heights n) :
    fieldSum f x ^ 2 ≤ 4 * (n:ℝ)^2 * (∑ i, f i^2) * grad x := by
  have hd : fieldSum f x = ∑ i, f i * (x i - fullMean x) := by
    simp only [fieldSum, mul_sub, sum_sub_distrib, ← sum_mul, hf, zero_mul, sub_zero]
  rw [hd]
  apply (sum_mul_sq_le_sq_mul_sq univ f _).trans
  exact (mul_le_mul_of_nonneg_left (cell_poincare hn x)
    (sum_nonneg fun _ _ => sq_nonneg _)).trans (le_of_eq (by ring))

def rowMean (x : Heights n) (k : Fin n) := (∑ i, x (i,k)) / (n:ℝ)

theorem trace_mean (hn : 0 < n) (x : Heights n) (k : Fin n) :
    (rowMean x k - fullMean x)^2 ≤ grad x := by
  have he : rowMean x k = fullMean (fun i => x (i.1,k)) := by
    simp only [rowMean,fullMean, Fintype.sum_prod_type_right, sum_const, nsmul_eq_mul,
      card_univ, Fintype.card_fin]
    field_simp
  have ht : rowMean x k - fullMean x = fullMean (fun i => x (i.1,k) - x i) := by
    rw [he]; unfold fullMean; rw [sum_sub_distrib, sub_div]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  rw [ht]
  apply (site_jensen hn _).trans
  apply (sum_le_sum (fun i _ => col_grad x i.1 k i.2)).trans
  rw [← mul_sum,Fintype.sum_prod_type_right]
  simp [budget_sum,sq, mul_assoc]

def regionMean (s : Finset (Site n)) (x : Heights n) := (∑ i ∈ s, x i) / (s.card:ℝ)

theorem region_trace (hn : 0 < n) (x : Heights n) (s : Finset (Site n))
    (hs : 0 < s.card) :
    s.card * (regionMean s x - fullMean x)^2 ≤ 4 * (n:ℝ)^2 * grad x := by
  have he : regionMean s x - fullMean x = (∑ i ∈ s, (x i-fullMean x)) / (s.card:ℝ) := by
    rw [regionMean, sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
  rw [he]
  apply le_trans _ (cell_poincare hn x)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun _ _ _ => sq_nonneg _))
  have h := sum_range_cs s (fun i => x i-fullMean x)
  field_simp
  nlinarith only [h]

theorem collar_bound (hn : 0 < n) (x : Heights n) (s : Finset (Site n))
    (hs : n^2 ≤ 2 * s.card) :
    ∑ i, (x i - regionMean s x)^2 ≤ 24 * (n:ℝ)^2 * grad x := by
  have hp : 0 < s.card := by nlinarith
  have h' := region_trace hn x s hp
  have hc : (n:ℝ)^2 ≤ 2 * s.card := by exact_mod_cast hs
  refine (sum_le_sum fun i _ => show (x i-regionMean s x)^2 ≤
    2 * (x i-fullMean x)^2 + 2 * (regionMean s x-fullMean x)^2 by
    nlinarith [sq_nonneg (x i+regionMean s x-2*fullMean x)]).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, site_card, Nat.cast_pow]
  nlinarith only [h', cell_poincare hn x,
    mul_le_mul_of_nonneg_right hc (sq_nonneg (regionMean s x-fullMean x))]

end Debye.Grid

