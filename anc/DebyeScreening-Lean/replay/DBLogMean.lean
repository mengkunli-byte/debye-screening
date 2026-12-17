import DBLogApprox
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage

/-! Exact circle logarithm, and its two smooth approximations. -/
open MeasureTheory Set
noncomputable section
namespace Debye.Radial

variable {a b δ : ℝ}

def safeLog (a : ℝ) (y x : Plane) : ℝ := Real.log (max a (sep x y))

def circLog (a : ℝ) (x y : Plane) : ℝ := mean x a (safeLog a y)

lemma safeLog_cont (ha : 0 < a) (y : Plane) : Continuous (safeLog a y) :=
  (continuous_const.max (sep_cont _)).log fun _ => (ha.trans_le (le_max_left _ _)).ne'

lemma avg_sub {v w : Plane → ℝ} (x : Plane) (ha : 0 ≤ a)
    (hv : Continuous v) (hw : Continuous w) :
    mean x a (fun y => v y - w y) = mean x a v - mean x a w := by
  have h : Continuous (fun z : ℂ => (z.re,z.im)) := by fun_prop
  exact Real.circleAverage_fun_sub
    ((hv.comp h).continuousOn.circleIntegrable ha) ((hw.comp h).continuousOn.circleIntegrable ha)

lemma avg_const (x : Plane) (a c : ℝ) : mean x a (fun _ => c) = c :=
  Real.circleAverage_const _ _ _

lemma avg_sum {ι : Type} [Fintype ι] (x : Plane) (ha : 0 ≤ a)
    (u : ι → Plane → ℝ) (c : ι → ℝ) (hu : ∀ i, Continuous (u i)) :
    mean x a (fun y => ∑ i, c i * u i y) = ∑ i, c i * mean x a (u i) := by
  have h : Continuous (fun z : ℂ => (z.re,z.im)) := by fun_prop
  unfold mean
  simp_rw [←smul_eq_mul]
  rw [Real.circleAverage_fun_sum]
  · exact Finset.sum_congr rfl fun _ _ => Real.circleAverage_fun_smul
  · exact fun i _ => ((continuous_const (y:=c i)).smul ((hu i).comp h)).continuousOn.circleIntegrable ha

lemma circLog_self (ha : 0 < a) (x : Plane) : circLog a x x = Real.log a := by
  unfold circLog mean
  apply Real.circleAverage_const_on_circle
  intro z hz
  rw [Metric.mem_sphere,abs_of_pos ha] at hz
  have hd : sep (z.re,z.im) x = a := (sep_dist _ _).trans hz
  simp [safeLog,hd]

lemma circLog_eq (ha : 0 < a) {x y : Plane} (h : 2*a ≤ sep x y) :
    circLog a x y = Real.log (sep x y) := by
  have hs : ‖cpx x-cpx y‖ = sep x y := by rw [sep_dist,Complex.dist_eq]
  have hlog : 1 ≤ |a⁻¹ * ‖cpx x-cpx y‖| := by
    apply le_trans _ (le_abs_self _)
    rw [hs,inv_mul_eq_div,le_div_iff₀ ha]
    linarith
  have he : circLog a x y =
      Real.circleAverage (fun z => Real.log ‖z - cpx y‖) (cpx x) a := by
    unfold circLog mean
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [Metric.mem_sphere, abs_of_pos ha] at hz
    have hz' : sep (z.re,z.im) x = a := (sep_dist _ _).trans hz
    have hm : a ≤ sep (z.re,z.im) y := by
      have hh := sep_tri x (z.re,z.im) y
      rw [sep_symm x (z.re,z.im),hz'] at hh; linarith
    change safeLog a y (z.re,z.im) = Real.log ‖z-cpx y‖
    rw [safeLog,max_eq_right hm,sep_dist,Complex.dist_eq]
    rfl
  rw [he,circleAverage_log_norm_sub_const_eq_log_radius_add_posLog ha.ne',
    Real.posLog_eq_log hlog,hs,inv_mul_eq_div,Real.log_div (by linarith) ha.ne']
  ring

lemma mean_inner (ha : 0 < a) (hδ : 0 < δ) (hab : a+δ ≤ b-δ)
    (x y : Plane) (hb : a+sep x y ≤ b) :
    |mean x a (pot y a b δ) - (Real.log b - circLog a x y)| ≤ 2*δ*(1/a) := by
  rw [circLog, ← avg_const x a (Real.log b),
    ← avg_sub x ha.le continuous_const (safeLog_cont ha y)]
  apply avg_perturb _ _ _ _ (pot_smooth y ha hδ b).continuous
    (continuous_const.sub (safeLog_cont ha y))
  intro θ
  exact profile_est ha hδ hab (by linarith [sep_tri (pt x a θ) x y,sep_pt x ha θ])

lemma mean_outer (ha : 0 < a) (hδ : 0 < δ) (x y : Plane) (hb : a+sep x y ≤ b) :
    |mean x b (pot y a b δ)| ≤ sep x y / (b-sep x y) := by
  have hsep : 0 ≤ sep x y := by rw [sep_dist]; exact dist_nonneg
  have hb' : 0 < b := by linarith
  rw [← sub_zero (mean x b _),← avg_const x b 0]
  apply avg_perturb _ _ _ _ (pot_smooth y ha hδ b).continuous continuous_const
  intro θ
  rw [sub_zero]
  have ht := sep_tri (pt x b θ) y x
  rw [sep_pt x hb' θ,sep_symm y x] at ht
  simpa [pot] using profile_small (r:=sep (pt x b θ) y) (b:=b) ha hδ
    (h:=b-sep x y) (by linarith) (by linarith) (by linarith) (by linarith)

end Debye.Radial
