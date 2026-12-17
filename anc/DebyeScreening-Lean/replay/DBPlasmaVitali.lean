import Mathlib.MeasureTheory.Function.UnifTight
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Basic

/-! Local Vitali transfer: a uniform strict exponent >1 suffices.
No uniformity in the marks or in the box size is assumed. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Plasma

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem bounded_lp {F : ℕ → X → ℂ} {p B : ℝ} (hp : 1 < p)
    (hm : ∀ i, Measurable (F i)) (hi : ∀ i, Integrable (F i) μ)
    (hn : ∀ i, Integrable (fun x => ‖F i x‖^p) μ)
    (hb : ∀ i, (∫ x, ‖F i x‖^p ∂μ) ≤ B) :
    UniformIntegrable F 1 μ := by
  apply uniformIntegrable_of le_rfl (by simp) (fun i => (hm i).aestronglyMeasurable)
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hr₀ : (0:ℝ) < r := ENNReal.coe_pos.mp hr
  have h₀ : 0 < p-1 := sub_pos.mpr hp
  obtain ⟨C,hC,hC'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_rpow_atTop h₀).eventually (eventually_ge_atTop (B/(r:ℝ))))).exists
  let T : NNReal := ⟨C,hC.le⟩
  have hC₁ : 0 < C^(p-1) := Real.rpow_pos_of_pos hC _
  refine ⟨T,fun i => le_trans ?_ hr'.le⟩
  let S := {x | T ≤ ‖F i x‖₊}
  have hS : MeasurableSet S := measurableSet_le measurable_const (hm i).nnnorm
  have hI := (hi i).indicator hS
  rw [eLpNorm_one_eq_lintegral_enorm hI.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hI,ENNReal.ofReal_le_coe]
  apply le_of_mul_le_mul_left _ hC₁
  rw [← integral_const_mul]
  refine (integral_mono (hI.norm.const_mul _) (hn i) ?_).trans
    ((hb i).trans ((div_le_iff₀ hr₀).mp hC'))
  intro x
  dsimp only
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    have hx' : C ≤ ‖F i x‖ := hx
    have hxx : 0 < ‖F i x‖ := hC.trans_le hx'
    apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hC.le hx' h₀.le) hxx.le).trans
    rw [Real.rpow_sub_one hxx.ne',div_mul_cancel₀ _ hxx.ne']
  · rw [Set.indicator_of_notMem hx,norm_zero,mul_zero]
    exact Real.rpow_nonneg (norm_nonneg _) _

theorem vitali {F : ℕ → X → ℂ} {g : X → ℂ} {p B : ℝ} (hp : 1 < p)
    (hm : ∀ i, Measurable (F i)) (hi : ∀ i, Integrable (F i) μ)
    (hn : ∀ i, Integrable (fun x => ‖F i x‖^p) μ)
    (hb : ∀ i, (∫ x, ‖F i x‖^p ∂μ) ≤ B)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) atTop (𝓝 (g x))) :
    Integrable g μ ∧ Tendsto (fun i => ∫ x, F i x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hu := bounded_lp hp hm hi hn hb
  have hi' := hu.integrable_of_ae_tendsto hg
  have ht : UnifTight F 1 μ := by
    intro ε hε
    exact ⟨univ,measure_ne_top _ _,fun _ => by simp⟩
  have h := tendsto_Lp_of_tendsto_ae le_rfl (by simp) (fun i => (hi i).aestronglyMeasurable)
    (memLp_one_iff_integrable.mpr hi') hu.1 ht hg
  refine ⟨hi',tendsto_integral_of_L1 g hi'.aestronglyMeasurable (Eventually.of_forall hi) ?_⟩
  exact h.congr (fun i => eLpNorm_one_eq_lintegral_enorm ((hi i).sub hi').aestronglyMeasurable)

end Debye.Plasma
