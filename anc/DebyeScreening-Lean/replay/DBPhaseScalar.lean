import DBPhaseGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory

/-! # The integrable singularity and the cubic tail in phase recovery -/
noncomputable section
namespace Debye.Recovery

private lemma sinh_mul {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx
    Real.continuous_sinh.continuousOn fun t _ => Real.hasDerivAt_sinh t
  rw [Real.sinh_zero, sub_zero, sub_zero] at h
  have h₁ : Real.cosh c ≤ Real.cosh x :=
    Real.cosh_le_cosh.mpr (by rw [abs_of_pos hc.1, abs_of_pos hx]; exact hc.2.le)
  rw [← (eq_div_iff hx.ne').mp h, mul_comm]
  exact mul_le_mul_of_nonneg_left h₁ hx.le

lemma sinh_diff_abs (x : ℝ) : |Real.sinh x - x| = Real.sinh |x| - |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr (Real.self_le_sinh_iff.mpr hx))]
  · rw [abs_of_nonpos hx, abs_of_nonpos (sub_nonpos.mpr (Real.sinh_le_self_iff.mpr hx)),
      Real.sinh_neg]
    ring

lemma sinh_diff_exp (x : ℝ) : |Real.sinh x - x| ≤ Real.exp x + Real.exp (-x) := by
  rw [sinh_diff_abs, ← Real.abs_sinh, Real.sinh_eq]
  have e₁ := Real.exp_pos x
  have e₂ := Real.exp_pos (-x)
  exact (sub_le_self _ (abs_nonneg _)).trans (abs_le.mpr ⟨by linarith, by linarith⟩)

lemma sinh_diff_cubic {x M : ℝ} (h : |x| ≤ M) :
    |Real.sinh x - x| ≤ (Real.cosh M)^2 * |x|^3 := by
  have h₀ := abs_nonneg x
  have h₁ := Real.one_le_cosh |x|
  have h₂ := sinh_mul h₀
  have h₃ := Real.cosh_le_cosh.mpr (show ‖|x|‖ ≤ ‖M‖ by
    rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]; exact h.trans (le_abs_self _))
  have h₄ : (Real.sinh |x|)^2 ≤ (|x| * Real.cosh M)^2 := by
    exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr h₀)
      (h₂.trans (mul_le_mul_of_nonneg_left h₃ h₀)) 2
  have h₅ : Real.cosh |x| - 1 ≤ (|x| * Real.cosh M)^2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq |x|]
  rw [sinh_diff_abs]
  nlinarith [mul_le_mul_of_nonneg_left h₅ h₀]


/-- A scalar formulation applicable to any truncated norm.
C is evaluated only at the two endpoints (distance x and y from a third point).
The common additive constant of the covariance is removed. -/
structure Potential (α E h x u : ℝ) : Prop where
  cutoff : h ≤ x
  error : |u + α * Real.log x| ≤ E * (h / x)

variable {α E h x y u v r : ℝ}

lemma Potential.diff_bound (p : Potential α E h x u) (q : Potential α E h y v)
    (hp : 0 < h) (ha : 0 ≤ α) (he : 0 ≤ E) (hy : y ≤ x + 2*r) :
    Real.exp (u - v) ≤ Real.exp (2*E) * (1 + 2*r/x)^α := by
  have hx₀ := hp.trans_le p.cutoff
  have hy₀ := hp.trans_le q.cutoff
  have hlt : y/x ≤ 1 + 2*r/x := by
    rw [← div_self hx₀.ne', ← add_div]; gcongr
  have hu := (abs_le.mp p.error).2.trans
    (mul_le_of_le_one_right he ((div_le_one hx₀).mpr p.cutoff))
  have hv := (abs_le.mp q.error).1
  have hve := mul_le_of_le_one_right he ((div_le_one hy₀).mpr q.cutoff)
  have hs : Real.exp (u - v) ≤ Real.exp (2 * E) * (y/x)^α := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.exp_le_exp,
      Real.log_div hy₀.ne' hx₀.ne']
    linarith
  exact hs.trans <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hlt ha) (Real.exp_pos _).le

private lemma log_ratio (hx : 0 < x) (hy : 0 < y) (hr : 0 ≤ r)
    (hxy : |x-y| ≤ 2*r) (hf : 4*r ≤ x) :
    |Real.log y - Real.log x| ≤ 4 * (r/x) := by
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < y/x by positivity)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < x/y by positivity)
  rw [Real.log_div hy.ne' hx.ne'] at h₁
  rw [Real.log_div hx.ne' hy.ne'] at h₂
  rw [abs_le] at hxy
  have hx₂ : x ≤ 2*y := by linarith
  rw [abs_le]
  constructor
  · suffices x/y - 1 ≤ 4 * (r/x) by linarith
    rw [sub_le_iff_le_add, div_le_iff₀ hy]
    have h₃ := mul_le_mul_of_nonneg_left hx₂ (show 0 ≤ r/x by positivity)
    rw [div_mul_cancel₀ _ hx.ne'] at h₃
    linarith
  · refine h₁.trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hx, add_mul, mul_assoc, div_mul_cancel₀ _ hx.ne']
    linarith

lemma Potential.diff_small (p : Potential α E h x u) (q : Potential α E h y v)
    (hp : 0 < h) (ha : 0 ≤ α) (he : 0 ≤ E) (hr : h ≤ r)
    (hxy : |x-y| ≤ 2*r) (hf : 4*r ≤ x) :
    |u - v| ≤ (4*α + 3*E) * (r/x) := by
  have hx := hp.trans_le p.cutoff
  have hy := hp.trans_le q.cutoff
  have hl := mul_le_mul_of_nonneg_left (log_ratio hx hy (hp.le.trans hr) hxy hf) ha
  rw [← abs_of_nonneg ha] at hl
  rw [← abs_mul, abs_le, abs_of_nonneg ha] at hl
  have e₁ := abs_le.mp p.error
  have e₂ := abs_le.mp q.error
  have hx₂ : x ≤ 2*y := by linarith [(abs_le.mp hxy).2]
  have e₃ : h/y ≤ 2*(r/x) := by
    rw [div_le_iff₀ hy]
    have h₁ := mul_le_mul_of_nonneg_left hx₂ (div_nonneg (hp.le.trans hr) hx.le)
    rw [div_mul_cancel₀ _ hx.ne'] at h₁
    linarith
  have e₄ := mul_le_mul_of_nonneg_left e₃ he
  have e₅ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr hx.le) he
  rw [abs_le]
  constructor <;> linarith

end Debye.Recovery
