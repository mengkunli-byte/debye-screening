import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Infinitely smooth near-linear steps
For any loss L>1 a monotone ramp has derivative at most L and is exactly
constant on open neighborhoods of the endpoints. -/
open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff
noncomputable section
namespace Debye.Hat

structure Ramp (L : ℝ) where
  f : ℝ → ℝ
  gap : ℝ
  pos : 0 < gap
  small : gap < 1/2
  smooth : ContDiff ℝ ∞ f
  left : ∀ x, x ≤ gap → f x = 0
  right : ∀ x, 1-gap ≤ x → f x = 1
  slope : ∀ x, 0 ≤ deriv f x ∧ deriv f x ≤ L

theorem build {L : ℝ} (hL : 1 < L) : Nonempty (Ramp L) := by
  have hp : 0 < L := by linarith
  let a := 1/(2*L)
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a < 1/2 := by unfold a; gcongr; linarith
  obtain ⟨b,hb,hb'⟩ := exists_between h₁
  let β : ContDiffBump (1/2:ℝ) := ⟨a,b,ha,hb⟩
  have hc : Continuous (β : ℝ → ℝ) := (β.contDiff (n:=⊤)).continuous
  let m := ∫ x in (0:ℝ)..1, β x
  have hm : 2*a ≤ m := by
    have hs : (∫ x in 1/2-a..1/2+a, β x) = 2*a := by
      have he : (∫ x in 1/2-a..1/2+a, β x) = ∫ _ in 1/2-a..1/2+a, (1:ℝ) := by
        apply integral_congr
        intro x hx
        rw [uIcc_of_le (by linarith : 1/2-a ≤ 1/2+a)] at hx
        apply β.one_of_mem_closedBall
        rw [Metric.mem_closedBall,Real.dist_eq]
        exact abs_le.mpr ⟨by change -a ≤ _; linarith [hx.1],by change _ ≤ a; linarith [hx.2]⟩
      rw [he,intervalIntegral.integral_const,smul_eq_mul]; ring
    rw [← hs]
    exact integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun _ => β.nonneg) (hc.intervalIntegrable _ _)
  have hm' : 0 < m := by linarith
  let F : ℝ → ℝ := fun t => (∫ x in (0:ℝ)..t, β x) / m
  have hF (t : ℝ) : HasDerivAt F (β t/m) t :=
    (integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const m
  have hf : deriv F = fun t => β t/m := funext fun t => (hF t).deriv
  refine ⟨⟨F,1/2-b,by linarith,by linarith,?_,?_,?_,?_⟩⟩
  · apply contDiff_infty_iff_deriv.mpr
    rw [hf]
    exact ⟨fun t => (hF t).differentiableAt, β.contDiff.div_const m⟩
  · intro t ht
    have he : (∫ x in (0:ℝ)..t, β x) = ∫ _ in (0:ℝ)..t, (0:ℝ) := by
      apply integral_congr
      intro x hx
      apply β.zero_of_le_dist
      rw [Real.dist_eq]
      change b ≤ _
      exact le_trans (show b ≤ -(x-1/2) by
        have hu : x ≤ 1/2-b := hx.2.trans (max_le (by linarith) ht)
        linarith) (neg_le_abs _)
    simp [F,he]
  · intro t ht
    have he : (∫ x in (1:ℝ)..t, β x) = ∫ _ in (1:ℝ)..t, (0:ℝ) := by
      apply integral_congr
      intro x hx
      apply β.zero_of_le_dist
      rw [Real.dist_eq]
      change b ≤ _
      exact le_trans (show b ≤ x-1/2 by
        have hu : 1/2+b ≤ x := (le_min (by linarith) (by linarith) :
          1/2+b ≤ min (1:ℝ) t).trans hx.1
        linarith) (le_abs_self _)
    have hh := integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable 0 1)
      (hc.intervalIntegrable 1 t)
    rw [he,intervalIntegral.integral_zero,add_zero] at hh
    unfold F
    rw [← hh]
    exact div_self hm'.ne'
  · intro t
    rw [hf]
    refine ⟨div_nonneg β.nonneg hm'.le,(div_le_iff₀ hm').mpr (β.le_one.trans ?_)⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left hm hp.le)
    unfold a
    field_simp
    exact le_rfl

namespace Ramp
variable {L : ℝ} (R : Ramp L)

lemma diff : Differentiable ℝ R.f := R.smooth.differentiable (by simp)

lemma mono : Monotone R.f := monotone_of_deriv_nonneg R.diff fun x => (R.slope x).1

lemma nonneg (x : ℝ) : 0 ≤ R.f x := by
  rcases le_total x R.gap with h|h
  · rw [R.left x h]
  · simpa only [R.left R.gap le_rfl] using R.mono h

lemma le_one (x : ℝ) : R.f x ≤ 1 := by
  rcases le_total x (1-R.gap) with h|h
  · simpa only [R.right (1-R.gap) le_rfl] using R.mono h
  · rw [R.right x h]

lemma slope_lt {x : ℝ} (h : deriv R.f x ≠ 0) : 0 < x ∧ x < 1 := by
  constructor
  · by_contra! hx
    have e : R.f =ᶠ[𝓝 x] (fun _ => 0) :=
      (eventually_lt_nhds (hx.trans_lt R.pos)).mono fun t ht => R.left t ht.le
    exact h (e.deriv_eq.trans (deriv_const x (0:ℝ)))
  · by_contra! hx
    have e : R.f =ᶠ[𝓝 x] (fun _ => 1) :=
      (eventually_gt_nhds (show 1-R.gap < x by linarith [R.pos])).mono fun t ht => R.right t ht.le
    exact h (e.deriv_eq.trans (deriv_const x (1:ℝ)))

def α := 1 - ∫ x in (0:ℝ)..1, R.f x

lemma hα : 0 ≤ R.α ∧ R.α ≤ 1 := by
  have h : (∫ x in (0:ℝ)..1, R.f x) ≤ ∫ _ in (0:ℝ)..1, (1:ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num) (R.smooth.continuous.intervalIntegrable _ _)
      intervalIntegrable_const (fun x _ => R.le_one x)
  simp at h
  have g : 0 ≤ ∫ x in (0:ℝ)..1, R.f x := intervalIntegral.integral_nonneg (by norm_num)
    fun x _ => R.nonneg x
  exact ⟨sub_nonneg.mpr h,sub_le_self _ g⟩

end Ramp
end Debye.Hat
