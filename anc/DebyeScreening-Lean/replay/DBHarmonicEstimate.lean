import DBHarmonicShell
open Finset
noncomputable section
namespace Debye.Grid
open Shell
variable {n : ℕ}

def rayCost (x : Heights n) (b : ℝ) (f : Fin n → Fin n → Site n)
    (π : Site n → Fin n) (i : Fin n) :=
  2 * ∑ k, (x (f i k)-b)^2 + 2*(n:ℝ)^2 * budget x π i

lemma ray_nonneg (x : Heights n) (b : ℝ) (f : Fin n → Fin n → Site n)
    (π : Site n → Fin n) (i : Fin n) : 0 ≤ rayCost x b f π i := by
  unfold rayCost budget diffCost
  positivity

lemma ray_upper (x : Heights n) (b : ℝ) (f : Fin n → Fin n → Site n)
    (π : Site n → Fin n) (i j : Fin n)
    (h : ∀ k, (x (f i j)-x (f i k))^2 ≤ n * budget x π i) :
    (n:ℝ) * (x (f i j)-b)^2 ≤ rayCost x b f π i := by
  have h' : ∀ k : Fin n, (x (f i j)-b)^2 ≤ 2 * (x (f i k)-b)^2 + 2*(n:ℝ)*budget x π i := by
    intro k
    nlinarith only [h k, sq_nonneg (x (f i j)-2*x (f i k)+b)]
  have ht := sum_le_sum (s:=univ) fun k _ => h' k
  rw [sum_add_distrib, ← mul_sum] at ht
  simp only [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  exact ht.trans (le_of_eq (by unfold rayCost; ring))

def levelCost (f : Fin n → ℝ) (z : Fin n) (k : ℕ) :=
  ∑ i ∈ univ.filter (fun i => Nat.dist z.val i.val = k), f i

lemma level_nonneg {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (z : Fin n) (k : ℕ) : 0 ≤ levelCost f z k :=
  sum_nonneg fun i _ => hf i

lemma level_ge {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    {z j : Fin n} {k : ℕ} (he : Nat.dist z.val j.val = k) :
    f j ≤ levelCost f z k :=
  single_le_sum (fun i _ => hf i) (mem_filter.mpr ⟨mem_univ _,he⟩)

lemma level_sum {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i)
    (z : Fin n) (R : ℕ) : ∑ k ∈ range (R+1), levelCost f z k ≤ ∑ i, f i := by
  let t := univ.filter (fun i : Fin n => Nat.dist z.val i.val ≤ R)
  have hm : ∀ i ∈ t, Nat.dist z.val i.val ∈ range (R+1) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ t) fun i _ _ => hf i)
  rw [← sum_fiberwise_of_maps_to (g:=fun i : Fin n => Nat.dist z.val i.val) hm]
  refine sum_le_sum fun k hk => le_of_eq ?_
  refine sum_congr ?_ fun _ _ => rfl
  ext j
  simp [t]
  rw [mem_range] at hk
  omega

def ray₁ (x : Heights n) (b : ℝ) := rayCost x b (fun r k => (r,k)) Prod.fst
def ray₂ (x : Heights n) (b : ℝ) := rayCost x b (fun r k => (k,r)) Prod.snd

def shellCharge (x : Heights n) (i : Site n) (b : ℝ) (k : ℕ) : ℝ :=
   levelCost (ray₁ x b) i.1 k + levelCost (ray₂ x b) i.2 k

lemma shellCharge_sum (x : Heights n) (i : Site n) (b : ℝ) (R : ℕ) :
    ∑ k ∈ range (R+1), shellCharge x i b k ≤
       4 * ∑ j, (x j-b)^2 + 4*(n:ℝ)^2 * grad x := by
  have h₁ : ∀ i, 0 ≤ ray₁ x b i := ray_nonneg _ _ _ _
  have h₂ : ∀ i, 0 ≤ ray₂ x b i := ray_nonneg _ _ _ _
  have hs : ∑ i, ray₁ x b i = 2 * ∑ j, (x j-b)^2 + 2*(n:ℝ)^2 * grad x := by
    simp only [ray₁,rayCost,sum_add_distrib,← mul_sum,budget_sum]
    rw [Fintype.sum_prod_type (fun j => (x j-b)^2)]
  have ht : ∑ i, ray₂ x b i = 2 * ∑ j, (x j-b)^2 + 2*(n:ℝ)^2 * grad x := by
    simp only [ray₂,rayCost,sum_add_distrib,← mul_sum,budget_sum]
    rw [Fintype.sum_prod_type_right (fun j => (x j-b)^2)]
  unfold shellCharge
  rw [sum_add_distrib]
  apply (add_le_add (level_sum h₁ _ _) (level_sum h₂ _ _)).trans
  rw [hs,ht]
  exact le_of_eq (by ring)

lemma shell_charge_bound (x : Heights n) (b : ℝ) (i j : Site n) {k : ℕ}
    (hk : shellIdx i j = k) : (n:ℝ) * (x j - b)^2 ≤ shellCharge x i b k := by
  have h₁ : ∀ i, 0 ≤ ray₁ x b i := ray_nonneg _ _ _ _
  have h₂ : ∀ i, 0 ≤ ray₂ x b i := ray_nonneg _ _ _ _
  unfold shellIdx at hk
  unfold shellCharge
  rcases max_choice (Nat.dist i.1.val j.1.val) (Nat.dist i.2.val j.2.val) with h|h
  · exact (ray_upper x b (fun r k => (r,k)) Prod.fst j.1 j.2
      (col_grad x j.1 j.2)).trans ((level_ge h₁ (h.symm.trans hk)).trans
        (le_add_of_nonneg_right (level_nonneg h₂ _ _)))
  · exact (ray_upper x b (fun r k => (k,r)) Prod.snd j.2 j.1
      (row_grad x j.2 j.1)).trans ((level_ge h₂ (h.symm.trans hk)).trans
        (le_add_of_nonneg_left (level_nonneg h₁ _ _)))

theorem LocalHarmonic.intermediate {x : Heights n} {i : Site n} {R : ℕ}
    (h : LocalHarmonic x i R) (hR : 2*R ≤ n) (b : ℝ) :
    (R+1:ℝ) * n * (x i - b)^2 ≤
       4 * ∑ j, (x j-b)^2 + 4*(n:ℝ)^2 * grad x := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.1.isLt
  have hu : ∀ k ∈ range (R+1), (n:ℝ) * (x i-b)^2 ≤ shellCharge x i b k := by
    intro k hk
    have hp : 0 ≤ shellCharge x i b k :=
      add_nonneg (level_nonneg (ray_nonneg _ _ _ _) _ _)
        (level_nonneg (ray_nonneg _ _ _ _) _ _)
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    refine h.maxsq hR (Nat.lt_succ_iff.mp (mem_range.mp hk)) (by positivity) ?_
    intro j hj
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact shell_charge_bound x b i j hj
  have hs := (sum_le_sum hu).trans (shellCharge_sum x i b R)
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc] using hs

theorem LocalHarmonic.collar {x : Heights n} {i : Site n} {R : ℕ}
    (h : LocalHarmonic x i R) (hR : 2*R ≤ n) (hl : n ≤ 64*(R+1))
    (s : Finset (Site n)) (hs : n^2 ≤ 2*s.card) :
    (x i - regionMean s x)^2 ≤ 6400 * grad x := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.1.isLt
  have h' : (n:ℝ) ≤ 64*(R+1:ℝ) := by exact_mod_cast hl
  have hb := collar_bound hn x s hs
  have hc := h.intermediate hR (regionMean s x)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  nlinarith only [hb, hc, mul_le_mul_of_nonneg_right h'
    (show 0 ≤ (n:ℝ) * (x i - regionMean s x)^2 by positivity)]

end Debye.Grid

