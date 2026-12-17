import DBPotFrullani

open MeasureTheory Real Set Filter Topology
open scoped FourierTransform
noncomputable section
namespace Debye.Pot

lemma total_RL {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun a => ∫ t, f t * cos (a*t)) atTop (𝓝 0) := by
  let F : ℝ → ℂ := fun t => (f t : ℂ)
  have hz : Tendsto (fun a => a/(2*π)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity : 0 < 2*π)).mono_right atTop_le_cocompact
  have hh := (Complex.continuous_re.tendsto _).comp ((Real.zero_at_infty_fourier F).comp hz)
  refine hh.congr' (Eventually.of_forall fun a => ?_)
  change (𝓕 F (a/(2*π))).re = _
  rw [fourier_real_eq_integral_exp_smul]
  let Y := fun t : ℝ => Complex.exp (((-2*π*t*(a/(2*π)):ℝ):ℂ)*Complex.I) • F t
  have hi : Integrable Y := by
    apply hf.norm.mono'
    · have hu : AEStronglyMeasurable F := hf.ofReal.1
      dsimp [Y]
      exact (show Continuous (fun t : ℝ =>
        Complex.exp (((-2*π*t*(a/(2*π)):ℝ):ℂ)*Complex.I)) by fun_prop).aestronglyMeasurable.smul hu
    · filter_upwards with t
      dsimp only [Y]
      generalize -2 * π * t * (a / (2 * π)) = q
      simp [F,Complex.norm_exp]
  change RCLike.re (∫ t, Y t) = _
  rw [← integral_re hi]
  apply integral_congr_ae
  filter_upwards with t
  change (Y t).re = _
  have he : -2*π*t*(a/(2*π)) = -(a*t) := by
    have hp := pi_pos
    field_simp
  unfold Y
  rw [he]
  simp [F,smul_eq_mul,Complex.mul_re,Complex.exp_re,mul_comm]

lemma positive_RL {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun a => ∫ t in Ioi (0:ℝ), f t * cos (a*t)) atTop (𝓝 0) := by
  refine (total_RL (hf.integrable_indicator measurableSet_Ioi)).congr'
    (Eventually.of_forall fun a => ?_)
  dsimp only
  rw [← integral_indicator measurableSet_Ioi]
  simp_rw [Set.indicator_mul_left]

end Debye.Pot
