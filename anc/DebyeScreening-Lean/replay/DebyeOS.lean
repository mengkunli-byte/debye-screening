import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Osterwalder--Schrader estimate.  The inputs are displayed in the signatures.
No field-theoretic assertion is taken as an axiom.  The first two lemmas
work before completion, even when the reflection norm is degenerate.
-/
noncomputable section
namespace Debye.OS
open Real

/-- A bounded nonnegative midpoint-log-convex sequence cannot increase
at its first step. The proof works also for terms equal to zero. -/
theorem convex_step (b : ℕ → ℝ) (C : ℝ) (h0 : ∀ n, 0 ≤ b n)
    (hlog : ∀ n, b (n+1)^2 ≤ b n * b (n+2))
    (hb : ∀ n, b n ≤ C) : b 1 ≤ b 0 := by
  have hstep (n : ℕ) : b (n+1) - b n ≤ b (n+2) - b (n+1) := by
    have h : 2 * b (n+1) ≤ b n + b (n+2) := by
      apply le_of_sq_le_sq _ (add_nonneg (h0 _) (h0 _))
      nlinarith only [hlog n, sq_nonneg (b n - b (n+2))]
    linarith
  have hlin (n : ℕ) : b 1 - b 0 ≤ b (n+1) - b n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hstep n)
  have hgr (n : ℕ) : b 0 + n * (b 1 - b 0) ≤ b n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; linarith [hlin n]
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((C - b 0)/(b 1 - b 0))
  have hh := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  linarith only [hh, hgr n, hb n]

/-- Removing the observable-dependent prefactor from a uniform rate.
For c=0 this is the contraction estimate before quotienting. -/
theorem diagonal_gap (R : ℝ → ℝ) (C c : ℝ)
    (h0 : ∀ u, 0 ≤ u → 0 ≤ R u)
    (hlog : ∀ u v, 0 ≤ u → 0 ≤ v → R ((u+v)/2)^2 ≤ R u * R v)
    (hb : ∀ u, 0 ≤ u → R u ≤ C * exp (-c*u))
    (t : ℝ) (ht : 0 ≤ t) : R t ≤ R 0 * exp (-c*t) := by
  let b (n : ℕ) : ℝ := R (n*t) * exp (c*(n*t))
  have hb0 (n : ℕ) : 0 ≤ b n := mul_nonneg (h0 _ (by positivity)) (exp_pos _).le
  have hb1 (n : ℕ) : b n ≤ C := by
    apply (mul_le_mul_of_nonneg_right (hb _ (by positivity)) (exp_pos _).le).trans
    rw [mul_assoc, ← exp_add, show -c * ((n:ℝ)*t) + c * ((n:ℝ)*t) = 0 by ring, exp_zero, mul_one]
  have hb2 (n : ℕ) : b (n+1)^2 ≤ b n * b (n+2) := by
    have he : ((n:ℝ) * t + ((n+2:ℕ):ℝ)*t) / 2 = ((n+1:ℕ):ℝ)*t := by
      push_cast; ring
    have h := hlog (n*t) (((n+2:ℕ):ℝ)*t) (by positivity) (by positivity)
    rw [he] at h
    unfold b
    rw [mul_pow, mul_mul_mul_comm (R _) (exp _), ← exp_add, pow_two (exp _), ← exp_add]
    have ee : c * (((n+1:ℕ):ℝ)*t) + c * (((n+1:ℕ):ℝ)*t) =
        c * ((n:ℝ)*t) + c * (((n+2:ℕ):ℝ)*t) := by push_cast; ring
    rw [ee]
    exact mul_le_mul_of_nonneg_right h (exp_pos _).le
  have h := convex_step b C hb0 hb2 hb1
  simp only [b, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, mul_zero, exp_zero, mul_one] at h
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact h

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : ℝ → H →L[ℂ] H)

/-- No positivity or norm bound is built into this semigroup assumption. -/
structure SymmetricFlow : Prop where
  at_zero : ∀ x, U 0 x = x
  add : ∀ r s, 0 ≤ r → 0 ≤ s → ∀ x, U (r+s) x = U r (U s x)
  symm : ∀ r, 0 ≤ r → ∀ x y, inner ℂ (U r x) y = inner ℂ x (U r y)

variable {U}

theorem reflected_half (h : SymmetricFlow U) (x : H) (t : ℝ) (ht : 0 ≤ t) :
    ‖inner ℂ x (U t x)‖ = ‖U (t/2) x‖ ^ 2 := by
  have e : U t x = U (t/2) (U (t/2) x) := by
    simpa only [add_halves] using h.add (t/2) (t/2) (by positivity) (by positivity) x
  rw [e, ← h.symm _ (by positivity), inner_self_eq_norm_sq_to_K, norm_pow]
  simp

theorem midpoint (h : SymmetricFlow U) (x : H) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖inner ℂ x (U ((u+v)/2) x)‖^2 ≤ ‖inner ℂ x (U u x)‖ * ‖inner ℂ x (U v x)‖ := by
  rw [reflected_half h x u hu, reflected_half h x v hv, add_div,
    h.add _ _ (by positivity) (by positivity), ← h.symm _ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- Uniform exponential contraction on the closure of the set tested.
No quantitative control of the constants C_x and no spectral theorem are required. -/
theorem semigroup_gap (h : SymmetricFlow U) (s : Set H) (c : ℝ)
    (hb : ∀ x ∈ s, ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → ‖inner ℂ x (U u x)‖ ≤ C * exp (-c*u))
    (t : ℝ) (ht : 0 ≤ t) (x : H) (hx : x ∈ closure s) :
    ‖U t x‖ ≤ exp (-c*t) * ‖x‖ := by
  have hsub : s ⊆ {y : H | ‖U t y‖ ≤ exp (-c*t) * ‖y‖} := by
    intro y hy
    obtain ⟨C, hC⟩ := hb y hy
    have hw := diagonal_gap (fun r => ‖inner ℂ y (U r y)‖) C c
      (fun _ _ => norm_nonneg _) (midpoint h y) hC (2*t) (by positivity)
    rw [reflected_half h y _ (by positivity), mul_div_cancel_left₀ _ (by norm_num),
      reflected_half h y 0 le_rfl, zero_div, h.at_zero] at hw
    change ‖U t y‖ ≤ exp (-c*t) * ‖y‖
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, pow_two (exp _), ← exp_add, mul_comm, show -c*t + -c*t = -c*(2*t) by ring]
    exact hw
  exact closure_minimal hsub (isClosed_le (U t).continuous.norm
    (continuous_const.mul continuous_norm)) hx

theorem vacuum_simple (h : SymmetricFlow U) (s : Set H) (c : ℝ) (hc : 0 < c)
    (hb : ∀ x ∈ s, ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → ‖inner ℂ x (U u x)‖ ≤ C * exp (-c*u))
    (v : H) (hv : inner ℂ v v = 1) (t : ℝ) (ht : 0 < t) (hfix : U t v = v)
    (hd : ∀ y : H, inner ℂ v y = 0 → y ∈ closure s)
    (x : H) (hx : U t x = x) : x = inner ℂ v x • v := by
  let y := x - inner ℂ v x • v
  have hy : y ∈ closure s := hd y (by simp only [y,inner_sub_right,inner_smul_right,hv,mul_one,sub_self])
  have hy' : U t y = y := by simp [y,hx,hfix]
  have H1 := semigroup_gap h s c hb t ht.le y hy
  rw [hy'] at H1
  have hlt : exp (-c*t) < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) ht)
  by_contra hn
  have hn' : 0 < ‖y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  exact (not_lt.mpr H1) (mul_lt_of_lt_one_left hn' hlt)

open Filter Topology
/-- A symmetric semigroup continuous from the right at zero has no kernel. -/
theorem no_kernel (h : SymmetricFlow U)
    (hcont : ∀ x : H, ContinuousWithinAt (fun s => U s x) (Set.Ici 0) 0)
    (t : ℝ) (ht : 0 ≤ t) (x : H) (hx : U t x = 0) : x = 0 := by
  have z (n : ℕ) : U (t*((1/2 : ℝ)^n)) x = 0 := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have he := reflected_half h x (t*(1/2)^n) (by positivity)
      rw [ih,inner_zero_right,norm_zero] at he
      rw [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm)
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have hh : Tendsto (fun n : ℕ => t*((1/2 : ℝ)^n)) atTop (𝓝[Set.Ici 0] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [mul_zero] using he.const_mul t, Eventually.of_forall
      (fun n => show 0 ≤ t*((1/2 : ℝ)^n) from by positivity)⟩
  have hz := (hcont x).tendsto.comp hh
  simp only [Function.comp_def, z, h.at_zero] at hz
  exact tendsto_nhds_unique hz tendsto_const_nhds
end Hilbert
end Debye.OS

