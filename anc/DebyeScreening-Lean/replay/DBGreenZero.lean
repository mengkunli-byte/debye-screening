import DBGreenPair
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! No zero-mode or logarithmic-integrability input is required in the
limit of the volume term of a local circle. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.GreenCut
open Radial

variable {x y : Plane} {R a : ℝ} (C : GreenCut x R)

private lemma shift_log_int (t R : ℝ) :
    IntegrableOn (fun r => |Real.log (r-t)|) (Icc (-R+t) (R+t)) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact ((intervalIntegral.intervalIntegrable_log' (a:=-R) (b:=R)).comp_sub_right t).abs.1

private lemma log_compare (y : Plane) (hy : sep y x ≤ R) :
    |Real.log (sep y x)| ≤
    |Real.log (y.1-x.1)| + |Real.log (y.2-x.2)| + |Real.log R| := by
  have hh := sep_ge y x
  rw [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  by_cases h : y = x
  · subst y; simp [sep]
  have hpos : 0 < sep y x := lt_of_lt_of_le (dist_pos.mpr h) (sep_ge y x)
  have t := (Real.log_le_log hpos hy).trans (le_abs_self _)
  apply abs_le.mpr
  constructor
  · by_cases h₁ : y.1 = x.1
    · have h₂ : y.2 ≠ x.2 := fun hh => h (Prod.ext h₁ hh)
      have hi := Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr h₂))
        ((le_max_right _ _).trans hh)
      rw [Real.log_abs] at hi
      linarith [neg_abs_le (Real.log (y.2-x.2)),abs_nonneg (Real.log (y.1-x.1)),abs_nonneg (Real.log R)]
    · have hi := Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr h₁))
        ((le_max_left _ _).trans hh)
      rw [Real.log_abs] at hi
      linarith [neg_abs_le (Real.log (y.1-x.1)),abs_nonneg (Real.log (y.2-x.2)),abs_nonneg (Real.log R)]
  · exact t.trans (le_add_of_nonneg_left (by positivity))

theorem T_integrable {f : Plane → ℝ} (hf : Continuous f) :
    Integrable (fun y => C.T 0 y * f y) := by
  let A := Icc (-R+x.1) (R+x.1)
  let B := Icc (-R+x.2) (R+x.2)
  let U := A ×ˢ B
  have hc : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have hu (y : Plane) (hy : sep y x ≤ R) : y ∈ U := by
    have hh := (sep_ge y x).trans hy
    rw [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs,
      max_le_iff,abs_le,abs_le] at hh
    exact ⟨⟨by linarith [hh.1.1],by linarith [hh.1.2]⟩,⟨by linarith [hh.2.1],by linarith [hh.2.2]⟩⟩
  have hh : IntegrableOn (fun y : Plane =>
      |Real.log (y.1-x.1)| + |Real.log (y.2-x.2)| + |Real.log R|) U := by
    have h₁ : Integrable (fun r => |Real.log (r-x.1)|) (volume.restrict A) := shift_log_int _ _
    have h₂ : Integrable (fun r => |Real.log (r-x.2)|) (volume.restrict B) := shift_log_int _ _
    unfold IntegrableOn U
    rw [Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict]
    exact ((h₁.comp_fst _).add (h₂.comp_snd _)).add (integrable_const _)
  have hχ : IntegrableOn (fun y => C.χ.1 y * (-Real.log (max 0 (sep y x)))) U := by
    refine Integrable.mono' hh ?_ (Eventually.of_forall ?_)
    · exact (C.χ.diff.continuous.measurable.mul
        (Real.measurable_log.comp ((continuous_const.max (sep_cont x)).measurable)).neg).aestronglyMeasurable
    intro y
    by_cases hy : sep y x ≤ R
    · rw [max_eq_right ((dist_nonneg (x:=y) (y:=x)).trans (sep_ge y x)),norm_mul,norm_neg,
        Real.norm_eq_abs,abs_of_nonneg (C.range y).1,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (C.range y).2).trans (log_compare y hy)
    · rw [C.base y (le_of_not_ge hy),zero_mul,norm_zero]
      positivity
  refine (hχ.mul_continuousOn hf.continuousOn hc).integrable_of_forall_notMem_eq_zero ?_
  intro y hy
  rw [C.base y (le_of_not_ge (mt (hu y) hy)),zero_mul,zero_mul]

lemma off_center (x : Plane) : ∀ᵐ y : Plane, 0 < sep y x := by
  have hh : ∀ᵐ y : Plane, y ≠ x := by
    rw [ae_iff]
    simp
  exact hh.mono fun y hy => (dist_pos.mpr hy).trans_le (sep_ge y x)

theorem T_integral {f : Plane → ℝ} (hf : Continuous f) :
    Tendsto (fun a => ∫ y, C.T a y * f y) (𝓝[>] (0 : ℝ)) (𝓝 (∫ y, C.T 0 y * f y)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (C.T_integrable hf).norm ?_
  · exact Eventually.of_forall fun a =>
      ((C.χ.diff.continuous.measurable.mul
        (Real.measurable_log.comp ((continuous_const.max (sep_cont x)).measurable)).neg).mul
        hf.measurable).aestronglyMeasurable
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with a ha
    filter_upwards [off_center x] with y hy
    rw [norm_mul,norm_mul,T,T,norm_mul,norm_mul,norm_neg,norm_neg,max_eq_right hy.le]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases le_total a (sep y x) with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonpos (Real.log_nonpos (hy.le.trans h) ha.le),
        abs_of_nonpos (Real.log_nonpos hy.le (h.trans ha.le))]
      exact neg_le_neg (Real.log_le_log hy h)
  · filter_upwards [off_center x] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hy)] with a ha
    rw [T,T,max_eq_right hy.le,max_eq_right ha.le]

end Debye.GreenCut

#print axioms Debye.GreenCut.T_integral
