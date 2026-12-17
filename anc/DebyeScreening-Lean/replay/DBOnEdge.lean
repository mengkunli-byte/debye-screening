import DBOnGraph

open Finset Function
noncomputable section
namespace Debye.Onsager
variable {I X : Type*} [DecidableEq I]

def target (τ : I → I) (S : Finset I) (i : I) (x : I → X) : Option X :=
  if τ i ∈ S.erase i then some (x (τ i)) else none

def row (B : X → ℝ) (K : X → X → ℝ) (t : Option X) (y : X) :=
  match t with
  | some z => K y z
  | none => B y

def marks (B : X → ℝ) (K : X → X → ℝ)
    (τ : I → I) (S : Finset I) (x : I → X) :=
  ∏ i ∈ S, row B K (target τ S i x) (x i)

lemma row_nn {B : X → ℝ} {K : X → X → ℝ}
    (hb : ∀ x, 1 ≤ B x) (hk : ∀ x y, 0 ≤ K x y) (t : Option X) (y : X) :
    0 ≤ row B K t y := by
  cases t
  · exact le_trans zero_le_one (hb _)
  · exact hk _ _

variable {B : X → ℝ} {K : X → X → ℝ}

lemma remove_arrow (hb : ∀ x, 1 ≤ B x) (hk : ∀ x y, 0 ≤ K x y)
    (τ : I → I) (S : Finset I) (i : I) (hi : i ∈ S) (x : I → X) (y : X) :
    marks B K τ S (update x i y) ≤
      row B K (target τ S i x) y * (∏ j ∈ incoming τ S i, K (x j) y) *
        marks B K τ (S.erase i) x := by
  have ht : target τ S i (update x i y) = target τ S i x := by
    unfold target
    split_ifs with h
    · rw [update_of_ne (mem_erase.mp h).1]
    · rfl
  unfold marks
  rw [← mul_prod_erase _ _ hi, update_self, ht, mul_assoc, incoming, prod_filter, ← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (row_nn hb hk _ _)
  refine Finset.prod_le_prod₀ (fun _ _ => row_nn hb hk _ _) ?_
  intro j hj
  have hji := (mem_erase.mp hj).1
  rw [update_of_ne hji]
  by_cases h : τ j = i
  · have HH : i ∈ S.erase j := mem_erase.mpr ⟨hji.symm,hi⟩
    simp only [h, ↓reduceIte, target, HH, update_self, row, mem_erase, ne_eq,
      not_true_eq_false, false_and, and_false]
    simpa using mul_le_mul_of_nonneg_left (hb (x j)) (hk (x j) y)
  · simp [target,h,ne_eq]

variable [Fintype I] [Fintype X] {p : I → X → ℝ} {c : I → ℝ} {R : Finset I}

/-- The constants include expectations of the one-legged boundary and
all kernel rows. Pair integrals are not required at the fixed mark. -/
structure GraphControl (p : I → X → ℝ) (c : I → ℝ) (R : Finset I)
    (B : X → ℝ) (K : X → X → ℝ) : Prop where
  prob : ∀ i, ∑ x, p i x = 1
  nn : ∀ i x, 0 ≤ p i x
  card : R.card ≤ 1
  Bge : ∀ x, 1 ≤ B x
  Knn : ∀ x y, 0 ≤ K x y
  Cnn : ∀ i, 0 ≤ c i
  one : ∀ i t, (i ∈ R → t = none) → ∑ y, p i y * row B K t y ≤ c i
  two : ∀ i ∉ R, ∀ t z, ∑ y, p i y * (row B K t y * K z y) ≤ c i

theorem GraphControl.bound (h : GraphControl p c R B K) (τ : I → I) (S : Finset I) :
    ∑ x, weights p x * marks B K τ S x ≤ ∏ i ∈ S, c i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp only [marks, prod_empty, mul_one]
    exact (weights_total p h.prob).le
  obtain ⟨i,hi,hd,hr⟩ := eliminable τ S R h.card hs
  have hl := ih (S.erase i) (erase_ssubset hi)
  have hp (x : I → X) : 0 ≤ weights p x :=
    prod_nonneg fun j _ => h.nn j _
  have hh (x : I → X) (t : Option X) (ht : i ∈ R → t = none) :
      (∑ y, p i y * (row B K t y * (∏ j ∈ incoming τ S i, K (x j) y))) ≤ c i := by
    rcases (incoming τ S i).eq_empty_or_nonempty with he|he
    · simpa only [he,prod_empty,mul_one] using h.one i t ht
    · have heq : i ∉ R := fun hn => he.ne_empty (by simp [incoming,hr hn])
      obtain ⟨j,hj⟩ := card_eq_one.mp (show (incoming τ S i).card = 1 by
        have := card_pos.mpr he; omega)
      simpa only [hj,prod_singleton] using h.two i heq t (x j)
  rw [resample p h.prob i, ← prod_erase_mul _ _ hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (h.Cnn i))
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [mul_assoc,mul_comm (marks _ _ _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (hp x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hh x (target τ S i x) (fun hn => by simp [target,hr hn]))
    (show 0 ≤ marks B K τ (S.erase i) x from prod_nonneg fun _ _ => row_nn h.Bge h.Knn _ _))
  rw [sum_mul]
  apply sum_le_sum
  intro y _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (remove_arrow h.Bge h.Knn τ S i hi x y) (h.nn i _)

end Debye.Onsager
