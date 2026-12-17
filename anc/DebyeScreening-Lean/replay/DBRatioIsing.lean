import DBRatioBondLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! A division-free comparison of Ising partition sums. This is the
high-temperature expansion on a finite graph. It holds for arbitrary
signs of the smaller coupling array. -/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Spin
variable {ι : Type} [Fintype ι]

abbrev Signs (ι : Type) := ι → Bool

def val (s : Bool) : ℝ := if s then -1 else 1

lemma val_mul (s t : Bool) : val (s ^^ t) = val s * val t := by
  cases s <;> cases t <;> simp [val]

@[simp] lemma val_sq (s : Bool) : val s ^ 2 = 1 := by cases s <;> simp [val]
@[simp] lemma val_abs (s : Bool) : |val s| = 1 := by cases s <;> simp [val]

def spin (s : Signs ι) (x : ι → ℝ) (i : ι) := val (s i) * x i
def pair (s : Signs ι) (e : ι × ι) := val (s e.1) * val (s e.2)

def xor (s t : Signs ι) : Signs ι := fun i => s i ^^ t i
def toggle (s : Signs ι) : Equiv.Perm (Signs ι) where
  toFun := xor s
  invFun := xor s
  left_inv t := by funext i; unfold xor; cases s i <;> cases t i <;> rfl
  right_inv t := by funext i; unfold xor; cases s i <;> cases t i <;> rfl

omit [Fintype ι] in
lemma pair_mul (s t : Signs ι) (e : ι × ι) :
    pair (toggle s t) e = pair s e * pair t e := by
  change pair (xor s t) e = _
  simp only [pair,xor,val_mul]
  ring

omit [Fintype ι] in
lemma pair_abs (s : Signs ι) (e : ι × ι) : |pair s e| = 1 := by
  simp [pair, abs_mul]

def charSum (T : Finset (ι × ι)) := ∑ s : Signs ι, ∏ e ∈ T,pair s e

lemma char_nonneg (T : Finset (ι × ι)) : 0 ≤ charSum T := by
  by_cases hx : ∀ s, 0 ≤ ∏ e ∈ T,pair s e
  · exact sum_nonneg fun s _ => hx s
  push Not at hx
  obtain ⟨s,hs⟩ := hx
  have hh := Equiv.sum_comp (toggle s) (fun t => ∏ e ∈ T,pair t e)
  simp only [pair_mul,prod_mul_distrib,← mul_sum] at hh
  change (∏ e ∈ T,pair s e) * charSum T = charSum T at hh
  by_contra! h
  exact (not_lt_of_ge (mul_pos_of_neg_of_neg hs h).le) (hh.trans_lt h)

def ising (E : Finset (ι × ι)) (J : ι × ι → ℝ) :=
  ∑ s : Signs ι, Real.exp (∑ e ∈ E,J e * pair s e)

def coeff (J : ι × ι → ℝ) (E T : Finset (ι × ι)) :=
  (∏ e ∈ T,Real.sinh (J e)) * (∏ e ∈ E \ T,Real.cosh (J e))

lemma high_temp (E : Finset (ι × ι)) (J : ι × ι → ℝ) :
    ising E J = ∑ T ∈ E.powerset, coeff J E T * charSum T := by
  have he (s : Signs ι) (e : ι × ι) :
      Real.exp (J e * pair s e) = Real.sinh (J e) * pair s e + Real.cosh (J e) := by
    rcases le_total 0 (pair s e) with h|h
    · have hp := (abs_of_nonneg h).symm.trans (pair_abs s e)
      rw [hp,mul_one,mul_one,add_comm,Real.cosh_add_sinh]
    · have hp : pair s e = -1 := by
        have ht := (abs_of_nonpos h).symm.trans (pair_abs s e)
        linarith
      rw [hp,mul_neg_one,mul_neg_one,add_comm,← sub_eq_add_neg,Real.cosh_sub_sinh]
  unfold ising charSum
  simp_rw [Real.exp_sum,he,prod_add,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun T _ => sum_congr rfl fun s _ => by unfold coeff; ring

omit [Fintype ι] in
lemma coeff_le {J K : ι × ι → ℝ} (E T : Finset (ι × ι)) (h : ∀ e, |J e| ≤ K e) :
    coeff J E T ≤ coeff K E T := by
  refine (le_abs_self _).trans ?_
  rw [coeff,coeff,abs_mul,abs_prod,abs_prod]
  refine mul_le_mul (prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_)
    (prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_)
    (prod_nonneg fun _ _ => abs_nonneg _)
    (prod_nonneg fun e _ => Real.sinh_nonneg_iff.mpr ((abs_nonneg _).trans (h e)))
  · exact fun e _ => by rw [Real.abs_sinh,Real.sinh_le_sinh]; exact h e
  · intro e _
    rw [abs_of_pos (Real.cosh_pos _),Real.cosh_le_cosh]
    exact (h e).trans (le_abs_self _)

theorem ising_le {J K : ι × ι → ℝ} (E : Finset (ι × ι)) (h : ∀ e, |J e| ≤ K e) :
    ising E J ≤ ising E K := by
  rw [high_temp,high_temp]
  exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (coeff_le E T h) (char_nonneg T)

end Debye.Spin
