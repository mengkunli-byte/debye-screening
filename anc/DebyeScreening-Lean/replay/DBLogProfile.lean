import DBProbe
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-! A smooth logarithmic profile with two adjustable transition layers.
All radial distances in analytic statements are Euclidean. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Debye.Radial

def gate (a b δ r : ℝ) : ℝ :=
  Real.smoothTransition ((r-a)/δ) * Real.smoothTransition ((b-r)/δ)

def slope (a b δ r : ℝ) : ℝ := gate a b δ r / r

def profile (a b δ r : ℝ) : ℝ := ∫ t in r..b, slope a b δ t

variable {a b δ r : ℝ}

lemma gate_nonneg (a b δ r : ℝ) : 0 ≤ gate a b δ r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma gate_le (a b δ r : ℝ) : gate a b δ r ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

lemma gate_left (hδ : 0 < δ) (hr : r ≤ a) : gate a b δ r = 0 := by
  rw [gate,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hδ.le),zero_mul]

lemma gate_right (hδ : 0 < δ) (hr : b ≤ r) : gate a b δ r = 0 := by
  rw [gate,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hδ.le),mul_zero]

lemma gate_mid (hδ : 0 < δ) (hr : a+δ ≤ r) (hs : r ≤ b-δ) : gate a b δ r = 1 := by
  have h : 1 ≤ (r-a)/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have h' : 1 ≤ (b-r)/δ := (le_div_iff₀ hδ).mpr (by linarith)
  simp [gate, Real.smoothTransition.one_of_one_le h, Real.smoothTransition.one_of_one_le h']

lemma slope_left (hδ : 0 < δ) (hr : r ≤ a) : slope a b δ r = 0 := by
  simp [slope,gate_left hδ hr]

lemma slope_right (hδ : 0 < δ) (hr : b ≤ r) : slope a b δ r = 0 := by
  simp [slope,gate_right hδ hr]

lemma slope_nonneg (ha : 0 < a) (hδ : 0 < δ) (b r : ℝ) : 0 ≤ slope a b δ r := by
  rcases le_total r a with hr|hr
  · exact (slope_left hδ hr).ge
  · exact div_nonneg (gate_nonneg _ _ _ _) (ha.le.trans hr)

lemma gate_smooth (a b δ : ℝ) : ContDiff ℝ ∞ (gate a b δ) := by
  have h := Real.smoothTransition.contDiff (n:=⊤)
  exact (h.comp (f:=fun r => (r-a)/δ) (by fun_prop)).mul (h.comp (f:=fun r => (b-r)/δ) (by fun_prop))

lemma slope_smooth (ha : 0 < a) (hδ : 0 < δ) (b : ℝ) : ContDiff ℝ ∞ (slope a b δ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ha] with t ht
    exact slope_left hδ (le_of_lt ht)
  · exact (gate_smooth a b δ).contDiffAt.div contDiffAt_id hr

lemma profile_deriv (ha : 0 < a) (hδ : 0 < δ) (b r : ℝ) :
    HasDerivAt (profile a b δ) (-slope a b δ r) r := by
  have hc := (slope_smooth ha hδ b).continuous
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma profile_smooth (ha : 0 < a) (hδ : 0 < δ) (b : ℝ) : ContDiff ℝ ∞ (profile a b δ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun r => (profile_deriv ha hδ b r).differentiableAt, ?_⟩
  rw [show deriv (profile a b δ) = -slope a b δ by
    exact funext fun r => (profile_deriv ha hδ b r).deriv]
  exact (slope_smooth ha hδ b).neg

lemma profile_right (hδ : 0 < δ) (hr : b ≤ r) : profile a b δ r = 0 := by
  unfold profile
  have he : (∫ t in r..b, slope a b δ t) = ∫ _ in r..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_ge hr] at ht
    exact slope_right hδ ht.1
  rw [he]
  simp

lemma profile_left (ha : 0 < a) (hδ : 0 < δ) (hr : r ≤ a) : profile a b δ r = profile a b δ a := by
  have hc := (slope_smooth ha hδ b).continuous
  have he : (∫ t in r..a, slope a b δ t) = ∫ _ in r..a, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hr] at ht
    exact slope_left hδ ht.2
  unfold profile
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable r a) (hc.intervalIntegrable a b), he]
  simp

lemma profile_lower (ha : 0 < a) (hδ : 0 < δ) (hr : r ≤ a)
    {x y : ℝ} (hx : a+δ ≤ x) (hy : y ≤ b-δ) (hxy : x ≤ y) :
    Real.log (y/x) ≤ profile a b δ r := by
  have hc := (slope_smooth ha hδ b).continuous
  have he : (∫ t in x..y, slope a b δ t) = ∫ t in x..y, 1/t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hxy] at ht
    rw [slope,gate_mid hδ (hx.trans ht.1) (ht.2.trans hy)]
  rw [integral_one_div (by rw [uIcc_of_le hxy]; intro h; linarith [h.1])] at he
  rw [profile_left ha hδ hr, profile, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a x) (hc.intervalIntegrable x b),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable x y) (hc.intervalIntegrable y b), he]
  exact le_add_of_nonneg_of_le (intervalIntegral.integral_nonneg (by linarith)
    (fun t _ => slope_nonneg ha hδ _ t)) (le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg (by linarith) (fun t _ => slope_nonneg ha hδ _ t)))

end Debye.Radial
