import DBGreenAnnulus

/-! Existence of the auxiliary local cutoffs at every positive radius. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Debye.GreenCut
open Radial

theorem exist (x : Plane) {R : ℝ} (hr : 0 < R) : Nonempty (GreenCut x R) := by
  let χ := fun y => gate (-R) R (R/2) (sep y x)
  let L := fun y => gate (R/6) (3*R) (R/6) (sep y x) * (-Real.log (sep y x))
  have hχt (y) (hy : sep y x ≤ R/2) : χ y = 1 :=
    gate_mid (by linarith) (by linarith [(dist_nonneg (x:=y) (y:=x)).trans (sep_ge y x)])
      (by linarith)
  have hχb (y) (hy : R ≤ sep y x) : χ y = 0 := gate_right (by linarith) hy
  have h₁ : ContDiff ℝ ∞ χ := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y = x
    · subst y
      apply (contDiffAt_const (c:=1)).congr_of_eventuallyEq
      have hx : sep x x < R/2 := by simpa [sep] using hr
      filter_upwards [(sep_cont x).continuousAt.eventually (gt_mem_nhds hx)] with z hz
      exact hχt z hz.le
    · exact (gate_smooth _ _ _).contDiffAt.comp y (f:=fun z => sep z x)
        (ContDiffAt.sqrt (by fun_prop) (sep_ne hy))
  have h₂ : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R)
    intro y hy
    exact Metric.mem_closedBall.mpr ((sep_ge _ _).trans (le_of_not_gt fun hi => hy (hχb y hi.le)))
  have h₃ : ContDiff ℝ ∞ L := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y = x
    · subst y
      apply (contDiffAt_const (c:=0)).congr_of_eventuallyEq
      have hx : sep x x < R/6 := by simpa [sep] using hr
      filter_upwards [(sep_cont x).continuousAt.eventually (gt_mem_nhds hx)] with z hz
      exact mul_eq_zero_of_left (gate_left (by linarith : 0 < R/6) hz.le) _
    · have hs : ContDiffAt ℝ ∞ (fun z => sep z x) y :=
        ContDiffAt.sqrt (by fun_prop) (sep_ne hy)
      have ht : 0 < sep y x := (dist_pos.mpr hy).trans_le (sep_ge _ _)
      exact ((gate_smooth _ _ _).contDiffAt.comp y hs).mul (hs.log ht.ne').neg
  have h₄ : HasCompactSupport L := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (3*R))
    intro y hy
    refine Metric.mem_closedBall.mpr ((sep_ge _ _).trans (le_of_not_gt fun hi => hy ?_))
    exact mul_eq_zero_of_left (gate_right (by linarith : 0 < R/6) hi.le) _
  refine ⟨hr,⟨χ,h₁,h₂⟩,⟨L,h₃,h₄⟩,hχt,hχb,fun _ => ⟨gate_nonneg ..,gate_le ..⟩,?_⟩
  intro y h₅ h₆
  change L y = _
  dsimp only [L]
  rw [gate_mid (by linarith : 0 < R/6) (by linarith) (by linarith),one_mul]

end Debye.GreenCut

#print axioms Debye.GreenCut.exist
