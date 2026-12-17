import DBNeumann
import DBLabels
import DBRatioNewman

/-! Bulk estimates required on the **free** vessel.  The first contains no
zero-mode assertion.  The second tests the principal mean before lifting. -/
open MeasureTheory Finset Filter
noncomputable section
namespace Debye.Grid

def NeutralChi (d z bK C : ℝ) : Prop :=
  ∀ᶠ N in (atTop : Filter ℕ), ∀ m : ℕ, N ≤ m → ∀ p : Site m,
    ∀ u : Heights m, (∑ i, u i) = 0 →
    (∫ x, (fieldSum u x)^2 ∂freeLaw p d (act d z bK (mesh N))) ≤
      C * (N:ℝ)^2 * ∑ i, (u i)^2

def AngleRisk (d z bK : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in (atTop : Filter ℕ), ∀ᶠ N in (atTop : Filter ℕ),
    ∀ p : Site (48*(s*N)+1), (freeLaw p d (act d z bK (mesh N))).real
      {v | Real.pi/8 < |Cross.principal (Real.pi/4) (averageH v)|} ≤ ε

variable {m : ℕ} {d : ℝ}

lemma quotientBare_integrable (p : Site m) (hd : 0 < d)
    (u : Heights m) (hu : (∑ i, u i) = 0) :
    Integrable (fun x => (∑ i, x i * u i)^2) (quotientBare p d) := by
  have hm : Continuous (readFree (n:=m)) := by unfold readFree centered averageH; fun_prop
  have hb := anchored p d hd
  have := (anchor p d).prob hb
  have hq := memLp_finsetSum univ fun i _ => ((anchor p d).coord_L2 hb i).mul_const (u i)
  have he : (fun x : Heights m × ℝ => (∑ i, readFree x i * u i)^2) =
      (fun x : Heights m => (∑ i, x i * u i)^2) ∘ Prod.fst := by
    ext x
    simp only [Function.comp_apply, readFree, centered, add_mul, sub_mul,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, hu, mul_zero, sub_zero, add_zero]
  rw [quotientBare, integrable_map_measure
    (show Continuous (fun x : Heights m => (∑ i, x i * u i)^2) by
      fun_prop).aestronglyMeasurable hm.aemeasurable]
  change Integrable (fun x => (∑ i, readFree x i * u i)^2) _
  rw [he]
  exact (Integrable.comp_fst_iff (show angleLaw ≠ 0 from NeZero.ne _)).2 hq.integrable_sq

lemma freeLaw_integrable (p : Site m) (hd : 0 < d) (A : ℝ)
    (u : Heights m) (hu : (∑ i, u i) = 0) :
    Integrable (fun x => (∑ i, x i * u i)^2) (freeLaw p d A) := by
  have := quotientBare_prob p hd
  let B := box m d A 0 .N
  have hc : Continuous (fun x => Real.exp (B.phaseSum x)) := by
    unfold RealBox.phaseSum; fun_prop
  have hi : Integrable (fun x => Real.exp (B.phaseSum x)) (quotientBare p d) := by
    refine (integrable_const (Real.exp B.budget)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact B.phaseSum_le x
  apply (integrable_tilted_iff hi _).mpr
  apply ((quotientBare_integrable p hd u hu).const_mul (Real.exp B.budget)).mono'
    (hc.mul (show Continuous (fun x : Heights m => (∑ i, x i * u i)^2) by
      fun_prop)).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (B.phaseSum_le x)) (sq_nonneg _)

end Debye.Grid
