import DBOnEdge
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-! Each ordinary row needs only two uniform estimates. B itself
need not have a uniform squared integral. -/
open Finset Function
noncomputable section
namespace Debye.Onsager
variable {I X : Type*} [DecidableEq I] [Fintype I] [Fintype X]
variable {p : I → X → ℝ} {c : I → ℝ} {R : Finset I} {B : X → ℝ} {K : X → X → ℝ}

/-- The neighbouring point represented by the diagonal index is an
exterior boundary, not an interaction at zero distance. -/
def arrow (B : X → ℝ) (K : X → X → ℝ) (x : I → X) (i j : I) :=
  if j = i then B (x i) else K (x i) (x j)

def majorant (B : X → ℝ) (K : X → X → ℝ) (x : I → X) :=
  ∏ i, ∑ j, arrow B K x i j

omit [Fintype X] in
lemma majorant_eq (B : X → ℝ) (K : X → X → ℝ) (x : I → X) :
    majorant B K x = ∑ τ, marks B K τ univ x := by
  rw [majorant,prod_univ_sum,Fintype.piFinset_univ]
  apply sum_congr rfl
  intro τ _
  apply prod_congr rfl
  intro i _
  by_cases h : τ i = i <;> simp [target,arrow,h,row]

omit [Fintype X] in
theorem majorant_nonneg (hb : ∀ x, 1 ≤ B x) (hk : ∀ x y, 0 ≤ K x y) (x : I → X) :
    0 ≤ majorant B K x := by
  apply prod_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  unfold arrow
  split
  · exact zero_le_one.trans (hb _)
  · exact hk _ _

theorem GraphControl.all_bound (h : GraphControl p c R B K) :
    ∑ x, weights p x * majorant B K x ≤
      (Fintype.card I : ℝ) ^ Fintype.card I * ∏ i, c i := by
  simp_rw [majorant_eq, mul_sum]
  rw [sum_comm]
  simpa only [sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow] using
    sum_le_sum (s := univ) (fun τ _ => h.bound τ univ)

theorem GraphControl.root (h : GraphControl p c R B K) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    ∑ x, weights p x * (majorant B K x) ^ a ≤
      ((Fintype.card I : ℝ) ^ Fintype.card I * ∏ i, c i) ^ a := by
  have hp (x : I → X) (_ : x ∈ univ) : 0 ≤ weights p x := prod_nonneg fun j _ => h.nn j _
  have hm (x : I → X) (_ : x ∈ univ) : majorant B K x ∈ Set.Ici (0:ℝ) :=
    majorant_nonneg h.Bge h.Knn x
  have H := (Real.concaveOn_rpow ha hu).le_map_sum hp (weights_total p h.prob) hm
  simp only [smul_eq_mul] at H
  exact H.trans (Real.rpow_le_rpow
    (sum_nonneg (fun x hx => mul_nonneg (hp x hx) (majorant_nonneg h.Bge h.Knn x)))
    h.all_bound ha)

structure Rows (m : X → ℝ) (B : X → ℝ) (K : X → X → ℝ) (C : ℝ) : Prop where
  nn : ∀ x, 0 ≤ m x
  prob : ∑ x, m x = 1
  Bge : ∀ x, 1 ≤ B x
  Knn : ∀ x y, 0 ≤ K x y
  Ksym : ∀ x y, K x y = K y x
  Cnn : 0 ≤ C
  boundB : ∑ y, m y * B y ≤ C
  boundK : ∀ x, ∑ y, m y * (K x y)^2 ≤ C
  cross : ∀ x, ∑ y, m y * (B y * K x y) ≤ C

variable {m : X → ℝ} {C : ℝ}
lemma Rows.one (h : Rows m B K C) (t : Option X) :
    ∑ y, m y * row B K t y ≤ C + 1 := by
  cases t with
  | none => exact h.boundB.trans (le_add_of_nonneg_right zero_le_one)
  | some x =>
    have hh := add_le_add (h.boundK x) h.prob.le
    rw [← sum_add_distrib] at hh
    apply le_trans _ hh
    apply sum_le_sum
    intro y _
    rw [row, h.Ksym y x]
    nlinarith [h.nn y,mul_nonneg (h.nn y) (sq_nonneg (K x y - 1)),
      mul_nonneg (h.nn y) (h.Knn x y)]

lemma Rows.two (h : Rows m B K C) (t : Option X) (z : X) :
    ∑ y, m y * (row B K t y * K z y) ≤ C + 1 := by
  cases t with
  | none => exact (h.cross _).trans (le_add_of_nonneg_right zero_le_one)
  | some x =>
    have hh := add_le_add (h.boundK x) (h.boundK z)
    rw [← sum_add_distrib] at hh
    have hl : ∑ y, m y * (row B K (some x) y * K z y) +
        ∑ y, m y * (row B K (some x) y * K z y) ≤ C + C := by
      rw [← sum_add_distrib]
      apply le_trans _ hh
      apply sum_le_sum
      intro y _
      rw [row, h.Ksym y x]
      nlinarith [mul_nonneg (h.nn y) (sq_nonneg (K x y - K z y))]
    linarith

omit [DecidableEq I] [Fintype I] in
lemma Rows.plain (h : Rows m B K C) :
    GraphControl (fun _ : I => m) (fun _ => C+1) ∅ B K :=
  ⟨fun _ => h.prob, fun _ => h.nn, by simp, h.Bge, h.Knn,
    fun _ => add_nonneg h.Cnn zero_le_one,
    fun _ t _ => h.one t,fun _ _ => h.two⟩

omit [Fintype I] in
lemma Rows.fixed (h : Rows m B K C) (i : I) (x : X) [DecidableEq X] :
    GraphControl (fun j => if j = i then (fun y => if y = x then (1:ℝ) else 0) else m)
      (fun j => if j = i then B x else C+1) {i} B K := by
  constructor
  · intro j
    by_cases hj : j = i <;> simp [hj,h.prob]
  · intro j y
    split
    · dsimp only; split <;> norm_num
    · exact h.nn y
  · simp
  · exact h.Bge
  · exact h.Knn
  · intro j
    split
    · exact zero_le_one.trans (h.Bge _)
    · exact add_nonneg h.Cnn zero_le_one
  · intro j t ht
    by_cases hj : j = i
    · have he := ht (by simp [hj])
      simp [he,hj,row]
    · simpa [hj] using h.one t
  · intro j hn t z
    simp only [mem_singleton] at hn
    simpa [hn] using h.two t z

end Debye.Onsager
