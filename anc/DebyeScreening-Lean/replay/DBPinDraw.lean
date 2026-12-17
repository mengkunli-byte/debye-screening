import DBRatioPin
import Mathlib.GroupTheory.Perm.Basic

/-!
# Independent pin choices, with histories retained (§5.3)

The pool is a deterministic separated net in the annulus. A uniform
permutation of the pool supplies the b auxiliary pins in order, without
replacement. The last coordinate is the independent contour radius.
At the last step we use the entire overlap function, i.e. a sum over
all enlarged contour pieces. The kernel being tested is allowed to
depend arbitrarily on all earlier pins, not on the one about to be used.
-/

noncomputable section
open Finset
namespace Debye.Pins

abbrev Sample (n : ℕ) (β : Type*) := Equiv.Perm (Fin n) × β

def Past {n : ℕ} {β : Type*} (i : ℕ) (ω ξ : Sample n β) :=
  ∀ j : Fin n, j.val < i → ω.1 j = ξ.1 j

def stride (R : ℝ) (b i : ℕ) : ℝ := if i=b then R else 1

def price (A R : ℝ) (b i : ℕ) := A*stride R b i/R^2

lemma price_nonneg {A : ℝ} (hA : 0 ≤ A) {R : ℝ} (hR : 0 ≤ R) (b i : ℕ) :
    0 ≤ price A R b i := by
  unfold price stride
  split <;> positivity

structure Plan (n : ℕ) (β X : Type*) [Fintype β] (b : ℕ) (A R : ℝ) where
  slots : b < n
  anchor : Fin n → X → ℝ
  contour : β → X → ℝ
  pos : ∀ u x, 0 ≤ anchor u x
  pos' : ∀ a x, 0 ≤ contour a x
  overlap : ∀ x, (∑ u, anchor u x) ≤ ((n-b:ℕ):ℝ)*(A/R^2)
  density : ∀ x, (∑ a, contour a x) ≤ (Fintype.card β:ℝ)*(A*R/R^2)

namespace Plan
variable {n b : ℕ} {β X : Type*} [Fintype β] {A R : ℝ}
   (U : Plan n β X b A R)

def patch (i : ℕ) (ω : Sample n β) (x : X) :=
  if h : i < b then U.anchor (ω.1 ⟨i,lt_trans h U.slots⟩) x else U.contour ω.2 x

lemma patch_nonneg (i : ℕ) (ω : Sample n β) (x : X) : 0 ≤ U.patch i ω x := by
  unfold patch
  split
  · apply U.pos
  · apply U.pos'

/-- A fixed later slot can replace the current one. This bijection fixes
all elements strictly before i. -/
lemma swap_sum {i : ℕ} (hi : i < b) (x : X) (f : Sample n β → ℝ)
    (hf : ∀ ω ξ, Past i ω ξ → f ω = f ξ)
    (k : Fin n) (hk : b ≤ k.val) :
    ∑ ω, U.patch i ω x * f ω = ∑ ω : Sample n β, U.anchor (ω.1 k) x * f ω := by
  let j : Fin n := ⟨i,lt_trans hi U.slots⟩
  let τ := Equiv.swap j k
  let e := Equiv.prodCongr (Equiv.mulRight τ) (Equiv.refl β)
  rw [← Equiv.sum_comp e (fun ω => U.patch i ω x * f ω)]
  apply sum_congr rfl
  intro ω _
  have h0 : Past i (e ω) ω := by
    intro l hl
    change ω.1 (Equiv.swap j k l) = ω.1 l
    have h : l ≠ j := by intro he; rw [he] at hl; exact (lt_irrefl i) hl
    have h' : l ≠ k := by intro he; rw [he] at hl; omega
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  rw [hf (e ω) ω h0,patch,dite_eq_left hi]
  change U.anchor (ω.1 (Equiv.swap j k j)) x * _ = _
  rw [Equiv.swap_apply_left]

theorem charge {i : ℕ} (hi : i ≤ b) (x : X) (f : Sample n β → ℝ)
    (hn : ∀ ω, 0 ≤ f ω) (hf : ∀ ω ξ, Past i ω ξ → f ω = f ξ) :
    ∑ ω, U.patch i ω x * f ω ≤ price A R b i * ∑ ω, f ω := by
  rcases eq_or_lt_of_le hi with h|h
  · subst i
    simp only [patch,lt_self_iff_false,dite_eq_right,not_false_eq_true,price,stride,ite_true,
      Fintype.sum_prod_type,mul_sum]
    by_cases he : Nonempty β
    · obtain ⟨a⟩ := he
      apply sum_le_sum
      intro π _
      have hc (b' : β) : f (π,b') = f (π,a) := hf _ _ fun _ _ => rfl
      simp_rw [hc]
      rw [← sum_mul,sum_const,card_univ,nsmul_eq_mul]
      convert mul_le_mul_of_nonneg_right (U.density x) (hn (π,a)) using 1
      ring
    · have : IsEmpty β := not_nonempty_iff.mp he
      simp
  · let k (t : Fin (n-b)) : Fin n := ⟨b+t.val,by omega⟩
    have hk : Function.Injective k := by
      intro t t' he
      have hval : b+t.val=b+t'.val := congrArg Fin.val he
      exact Fin.ext (by omega)
    have hb (ω : Sample n β) :
        ∑ t, U.anchor (ω.1 (k t)) x ≤ ((n-b:ℕ):ℝ)*(A/R^2) := by
      let f' : Fin n → ℝ := fun u => U.anchor (ω.1 u) x
      change ∑ t, f' (k t) ≤ _
      rw [← sum_image hk.injOn]
      apply (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => U.pos _ _)).trans
      exact le_trans (le_of_eq (Equiv.sum_comp ω.1 (fun u => U.anchor u x))) (U.overlap x)
    have hp : (0:ℝ) < ↑(n-b:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt U.slots
    apply le_of_mul_le_mul_left _ hp
    simp only [price,stride,ite_eq_right h.ne,mul_one]
    rw [← card_fin (n-b),← nsmul_eq_mul,← sum_const,card_fin]
    have hu (t : Fin (n-b)) (_ : t ∈ univ) :=
      U.swap_sum h x f hf (k t) (by simp [k])
    rw [sum_congr rfl hu,sum_comm]
    simp_rw [← sum_mul]
    rw [← mul_assoc,mul_sum]
    exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (hb ω) (hn ω)

end Plan
end Debye.Pins
