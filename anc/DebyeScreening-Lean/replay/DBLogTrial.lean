import DBLogChain

/-! An actual smooth test of controlled logarithmic energy. No
analytic estimate or existence theorem for a profile is assumed. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Debye
namespace Radial

variable {a b δ : ℝ}

lemma radial_sector (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) :
    (∫ r in Ioi (0:ℝ), r * (slope a b δ r)^2) ≤ Real.log (b/a) := by
  have hs : ∀ r ∉ Ioc a b, r * slope a b δ r ^ 2 = 0 := by
    intro r hr
    by_cases h : r ≤ a
    · rw [slope_left hδ h]; ring
    · have hb : b ≤ r := le_of_not_ge fun h' => hr ⟨lt_of_not_ge h, h'⟩
      rw [slope_right hδ hb]; ring
  have hs' : ∀ r ∉ Ioi (0:ℝ), r * slope a b δ r ^ 2 = 0 :=
    fun r hr => hs r (fun h => hr (ha.trans h.1))
  have hx : ∀ r ∈ uIcc a b, r ≠ (0:ℝ) := by
    rw [uIcc_of_le hab]
    exact fun r hr => (lt_of_lt_of_le ha hr.1).ne'
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs',
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hs, ← intervalIntegral.integral_of_le hab,
    ← integral_one_div (fun h => hx _ h rfl)]
  have hi : Continuous (fun r => r * slope a b δ r ^ 2) :=
    continuous_id.mul ((slope_smooth ha hδ b).continuous.pow 2)
  have hj : ContinuousOn (fun r : ℝ => 1 / r) (uIcc a b) :=
    continuousOn_const.div continuousOn_id hx
  refine intervalIntegral.integral_mono_on hab (hi.intervalIntegrable _ _)
    hj.intervalIntegrable ?_
  intro r hr
  have hr' := lt_of_lt_of_le ha hr.1
  have hsq : gate a b δ r ^ 2 ≤ 1 :=
    pow_le_one₀ (gate_nonneg _ _ _ _) (gate_le _ _ _ _)
  dsimp only [slope]
  rw [show r * (gate a b δ r / r)^2 = gate a b δ r ^ 2 / r by field_simp]
  gcongr

lemma pot_energy (x : Plane) (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) :
    (∫ y, e2 (pot x a b δ) y) ≤ 2 * Real.pi * Real.log (b/a) := by
  rw [← integral_add_left_eq_self _ x, ← integral_comp_polarCoord_symm]
  have he :
      (∫ p in polarCoord.target, p.1 • e2 (pot x a b δ) (x + polarCoord.symm p)) =
        ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi, (p.1 * slope a b δ p.1 ^ 2) * (1:ℝ)
            ∂(volume.prod volume) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (polarCoord.open_target.measurableSet)] with p hp
    have h : 0 < p.1 := hp.1
    rw [e2_polar x ha hδ b p h,smul_eq_mul,mul_one]
  rw [he,setIntegral_prod_mul (fun r => r * slope a b δ r ^ 2) (fun _ => 1),
    setIntegral_const,Real.volume_real_Ioo,max_eq_left (by linarith [Real.pi_pos]),smul_eq_mul,mul_one,
    show Real.pi - -Real.pi = 2 * Real.pi by ring,mul_comm]
  exact mul_le_mul_of_nonneg_left (radial_sector ha hab hδ) (by positivity)

end Radial

open Radial

theorem log_trial : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Plane) (ε R : ℝ), 0 < ε → ε ≤ R →
    ∃ u : Test, tsupport u.1 ⊆ Metric.ball x R ∧
      (∀ y, sep y x ≤ ε → u.1 y ≥ Real.log (R/ε) - C) ∧
      (∫ y, (fderiv ℝ u.1 y (1,0))^2 + (fderiv ℝ u.1 y (0,1))^2) ≤
        2*Real.pi*Real.log (R/ε)+C := by
  have h8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  refine ⟨Real.log 8,h8,?_⟩
  intro x ε R hε hR
  have hR' := lt_of_lt_of_le hε hR
  by_cases hs : 8*ε ≤ R
  · refine ⟨trial x hε (R/2) hε, (trial_support x hε _ hε).trans
      (Metric.closedBall_subset_ball (by linarith)), ?_, ?_⟩
    · intro y hy
      have h := profile_lower (b:=R/2) (x:=2*ε) (y:=R/4) hε hε hy
        (by linarith) (by linarith) (by linarith)
      rw [show R/4/(2*ε) = (R/ε)/8 by ring,Real.log_div (by positivity) (by norm_num)] at h
      exact h
    · have he := pot_energy x hε (show ε ≤ R/2 by linarith) hε
      refine he.trans (le_add_of_le_of_nonneg ?_ h8)
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hε.le))
        (by positivity)
  · refine ⟨⟨fun _ => 0,contDiff_const,HasCompactSupport.zero⟩,?_,?_,?_⟩
    · simp
    · intro y _
      exact sub_nonpos.mpr (Real.log_le_log (by positivity) ((div_le_iff₀ hε).mpr (le_of_not_ge hs)))
    · have hn : 0 ≤ Real.log (R/ε) := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
      have he : (∫ y, e2 (fun _ => 0) y) = 0 := by simp [e2]
      exact he.le.trans (add_nonneg (mul_nonneg (by positivity) hn) h8)

end Debye
#print axioms Debye.log_trial
