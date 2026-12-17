import DBTiltJoint
import DBSelection
import DBTranslation

/-! # A bounded finite-circle experiment
Joint measurability in the centre is required at each radius. No
measurability of paths on the uncountable probe space is assumed.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye

def cut (q : Square) (d ε : ℝ) (X : Probe → ℝ) : Sample :=
  (fun f => X (.test f),fun w => regularized q d ε w X)

lemma Square.core_finite (q : Square) (ε : ℝ) : IsFiniteMeasure (volume.restrict (q.core ε)) := by
  have hs : q.core ε ⊆ Metric.closedBall q.center (q.radius-ε) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_sub_iff_add_le.mpr (le_of_lt hz)
  exact ⟨by rw [Measure.restrict_apply_univ]; exact
    lt_of_le_of_lt (measure_mono hs) (isCompact_closedBall _ _).measure_lt_top⟩

lemma Weight.bound_core (q : Square) (ε : ℝ) (w : Weight) :
    Integrable w.toFun (volume.restrict (q.core ε)) := by
  have := q.core_finite ε
  obtain ⟨C,hC⟩ := w.bdd
  exact (integrable_const C).mono' w.meas.aestronglyMeasurable (ae_of_all _ hC)

lemma cut_bound (q : Square) (d ε : ℝ) (w : Weight) :
    ∃ C : ℝ, ∀ x, ‖(cut q d ε x).2 w‖ ≤ C := by
  refine ⟨‖ε ^ (-d)‖ * (∫ y in q.core ε, ‖w y‖), fun x => ?_⟩
  change ‖regularized _ _ _ _ _‖ ≤ _
  rw [regularized,norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  apply norm_integral_le_of_norm_le (w.bound_core q ε).norm
  exact ae_of_all _ fun y => by simp [Grid.phase_norm]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {b : Wall} {q : Square}
  {d ε : ℝ} {X : Ω → Probe → ℝ} {V : Ω → Weight → ℂ}

theorem GaussianBox.cut_meas (hg : GaussianBox b q d μ X) (he : 0 < ε) :
    Measurable (cut q d ε ∘ X) := by
  apply Measurable.prodMk (Measurable.of_eval fun f =>
    (measurable_pi_apply (Probe.test f)).comp hg.2.1)
  refine Measurable.of_eval ?_
  intro w
  have hm : Measurable (fun a : Ω × Plane =>
      w.toFun a.2 * phase (X a.1 (.circle a.2 ε))) := by
    exact (w.meas.comp measurable_snd).mul
      ((show Continuous phase by unfold phase; fun_prop).measurable.comp (hg.2.2.1 _ he))
  exact (show Measurable (fun _ : Ω => ε ^ (-d)) from measurable_const).smul
    (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (q.core ε))).measurable

def cutLaw (q : Square) (d ε : ℝ) (μ : Measure Ω) (X : Ω → Probe → ℝ) : Law :=
  μ.map (cut q d ε ∘ X)

theorem GaussianBox.cut_prob (hg : GaussianBox b q d μ X) (he : 0 < ε) :
    IsProbabilityMeasure (cutLaw q d ε μ X) :=
  (Measure.isProbabilityMeasure_map_iff (hg.cut_meas he).aemeasurable).mpr hg.1

theorem GaussianBox.cut_exp (hg : GaussianBox b q d μ X) (he : 0 < ε) :
    HasVertexExp (cutLaw q d ε μ X) := by
  intro w t ht
  have := hg.1
  obtain ⟨C,hC⟩ := cut_bound q d ε w
  rw [cutLaw,integrable_map_measure
    (show Measurable (fun a : Sample => Real.exp (t*‖a.2 w‖)) by fun_prop).aestronglyMeasurable
    (hg.cut_meas he).aemeasurable]
  refine (integrable_const (Real.exp (t*C))).mono' ?_ ?_
  · exact ((show Measurable (fun a : Sample => Real.exp (t*‖a.2 w‖)) by fun_prop).comp
      (hg.cut_meas he)).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (hC _) ht.le

theorem GaussianBox.raw_prob (hg : GaussianBox b q d μ X) (hv : VertexLimit q d μ X V) :
    IsProbabilityMeasure (μ.map (rawSample X V)) :=
  (Measure.isProbabilityMeasure_map_iff (raw_meas hg hv).aemeasurable).mpr hg.1

end Debye
