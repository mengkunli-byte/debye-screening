import DBLogProfile
import Mathlib.MeasureTheory.Group.Integral

/-! Real two-dimensional chain rule for radial profiles and their exact
support control, in the supplied product-norm model of the plane. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Debye.Radial

def pot (x : Plane) (a b δ : ℝ) (y : Plane) : ℝ := profile a b δ (sep y x)

variable {x y : Plane} {a b δ : ℝ}

lemma sep_ge (y x : Plane) : dist y x ≤ sep y x := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sep]
  exact max_le (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

lemma sep_ne (hy : y ≠ x) : (y.1-x.1)^2+(y.2-x.2)^2 ≠ 0 := by
  have hp : 0 < sep y x := lt_of_lt_of_le (dist_pos.mpr hy) (sep_ge y x)
  exact (Real.sqrt_pos.mp hp).ne'

lemma sep_cont (x : Plane) : Continuous (fun y => sep y x) := by unfold sep; fun_prop

lemma pot_smooth (x : Plane) (ha : 0 < a) (hδ : 0 < δ) (b : ℝ) :
    ContDiff ℝ ∞ (pot x a b δ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y = x
  · subst y
    apply (contDiffAt_const (c:=profile a b δ a)).congr_of_eventuallyEq
    have hx : sep x x < a := by simpa [sep]
    filter_upwards [(sep_cont x).continuousAt.eventually (gt_mem_nhds hx)] with z hz
    exact profile_left ha hδ (le_of_lt hz)
  · exact (profile_smooth ha hδ b).contDiffAt.comp y (f:=fun z => sep z x)
      (ContDiffAt.sqrt (by fun_prop) (sep_ne hy))

lemma pot_support (x : Plane) (a b : ℝ) (hδ : 0 < δ) :
    Function.support (pot x a b δ) ⊆ Metric.closedBall x b := by
  intro y hy
  by_contra hn
  exact hy (profile_right hδ ((le_of_not_ge (show ¬dist y x ≤ b from hn)).trans (sep_ge y x)))

def trial (x : Plane) {a : ℝ} (ha : 0 < a) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) : Test :=
  ⟨pot x a b δ, pot_smooth x ha hδ b,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x b) (pot_support x a b hδ)⟩

lemma trial_support (x : Plane) (ha : 0 < a) (b : ℝ) (hδ : 0 < δ) :
    tsupport (trial x ha b hδ).1 ⊆ Metric.closedBall x b :=
  closure_minimal (pot_support x a b hδ) Metric.isClosed_closedBall

lemma pot_deriv (ha : 0 < a) (hδ : 0 < δ) (b : ℝ) (hy : y ≠ x) (z : Plane) :
    fderiv ℝ (pot x a b δ) y z =
      -slope a b δ (sep y x) * (((y.1-x.1) * z.1 + (y.2-x.2) * z.2) / sep y x) := by
  have h₁ := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=y)).sub_const x.1).pow 2
  have h₂ := ((hasFDerivAt_snd (𝕜:=ℝ) (p:=y)).sub_const x.2).pow 2
  have he := (h₁.add h₂).sqrt (sep_ne hy)
  have hp := (profile_deriv ha hδ b (sep y x)).comp_hasFDerivAt y he
  change fderiv ℝ (profile a b δ ∘ fun z => sep z x) y z = _
  refine (congrArg (fun g : Plane →L[ℝ] ℝ => g z) hp.fderiv).trans ?_
  simp [smul_eq_mul, sep]
  ring

lemma sep_pol (x p : Plane) (hp : 0 < p.1) :
    sep (x + polarCoord.symm p) x = p.1 := by
  simp only [sep, Prod.fst_add, Prod.snd_add, add_sub_cancel_left, polarCoord_symm_apply]
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,Real.sqrt_sq hp.le]

lemma pol_ne (x p : Plane) (hp : 0 < p.1) : x + polarCoord.symm p ≠ x := by
  intro h
  have he := sep_pol x p hp
  rw [h] at he
  simp [sep] at he
  exact hp.ne he

def e2 (f : Plane → ℝ) (x : Plane) : ℝ :=
  (fderiv ℝ f x (1,0))^2 + (fderiv ℝ f x (0,1))^2

lemma e2_polar (x : Plane) (ha : 0 < a) (hδ : 0 < δ) (b : ℝ)
    (p : Plane) (hp : 0 < p.1) :
    e2 (pot x a b δ) (x + polarCoord.symm p) = (slope a b δ p.1)^2 := by
  rw [e2, pot_deriv ha hδ b (pol_ne x p hp), pot_deriv ha hδ b (pol_ne x p hp), sep_pol x p hp]
  simp [polarCoord_symm_apply,hp.ne', mul_pow]
  rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]

end Debye.Radial
