import DBKolmogorov
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Projective compactness from coordinate bounds

There is no uniform supremum over probes. Each finite subsystem is
controlled on its own member of one ultrafilter. Consistency follows
by continuity of finite projections; extension uses DBKolmogorov.
-/
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
noncomputable section

namespace Debye.Extension
variable {ι α : Type} {l : Filter α}

def CoordBound (l : Filter α) (v : α → Measure (ι → ℝ)) : Prop :=
  ∀ i, ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ᶠ j in l, (∫⁻ x, ENNReal.ofReal ‖x i‖ ∂v j) ≤ C

theorem tight_range {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (s : Set (ProbabilityMeasure E))
    {B : ℝ≥0∞} (hb : B ≠ ∞)
    (h : ∀ μ ∈ s, ∫⁻ x, ENNReal.ofReal ‖x‖ ∂(μ : Measure E) ≤ B) :
    IsCompact (closure s) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨∅,isCompact_empty,fun _ _ => htop.symm ▸ le_top⟩
  have ht := ENNReal.toReal_pos hε.ne' htop
  let R := B.toReal / ε.toReal + 1
  have hr : 0 < R := by unfold R; positivity
  have hR : B / ENNReal.ofReal R ≤ ε := by
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
    conv_lhs => rw [← ENNReal.ofReal_toReal hb]
    calc
      _ ≤ ENNReal.ofReal (ε.toReal * R) := ENNReal.ofReal_le_ofReal (by
        unfold R
        rw [mul_add,mul_div_cancel₀ _ ht.ne']
        linarith)
      _ = _ := by rw [ENNReal.ofReal_mul ht.le,ENNReal.ofReal_toReal htop]
  refine ⟨Metric.closedBall (0:E) R, isCompact_closedBall _ _,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div (μ:=(μ:Measure E))
    (f:=fun x => ENNReal.ofReal ‖x‖)
    (by fun_prop) (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).trans ?_)
  · intro x hx
    exact ENNReal.ofReal_le_ofReal (show R ≤ ‖x‖ from (by
      have : R < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
      exact this.le))
  · exact (ENNReal.div_le_div_right (h μ hμ) _).trans hR

def restrictProb (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (I : Finset ι) :
    ProbabilityMeasure (I → ℝ) := ⟨μ.map I.restrict, inferInstance⟩

theorem finite_bound {v : α → Measure (ι → ℝ)} (hv : CoordBound l v) (I : Finset ι) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ᶠ j in l, (∫⁻ x, ENNReal.ofReal ‖x‖ ∂(v j).map I.restrict) ≤ B := by
  choose C hc hC using hv
  refine ⟨∑ i : I, C i, by rw [← lt_top_iff_ne_top, ENNReal.sum_lt_top]; exact fun i _ => lt_top_iff_ne_top.mpr (hc i.val),?_⟩
  filter_upwards [eventually_all.mpr (fun i : I => hC i)] with j hj
  rw [lintegral_map (by fun_prop) (Finset.measurable_restrict I)]
  calc
    _ ≤ ∫⁻ x, ∑ i : I, ENNReal.ofReal ‖x i.val‖ ∂v j := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_sum_of_nonneg (f:=fun i : I => ‖x i.val‖) fun _ _ => norm_nonneg _]
      exact ENNReal.ofReal_le_ofReal ((pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg (f:=fun i : I => ‖x i.val‖) fun _ _ => norm_nonneg _)).mpr (fun i =>
          Finset.single_le_sum (f:=fun i : I => ‖x i.val‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ i)))
    _ ≤ _ := by
      rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
      exact Finset.sum_le_sum (fun i _ => hj i)

theorem limit_finite (u : Ultrafilter α) (v : α → Measure (ι → ℝ))
    [∀ i, IsProbabilityMeasure (v i)] (hv : CoordBound u v) (I : Finset ι) :
    ∃ μ : ProbabilityMeasure (I → ℝ),
      Tendsto (fun i => restrictProb (v i) I) u (𝓝 μ) := by
  obtain ⟨B,hB,hC⟩ := finite_bound hv I
  let S := {μ : ProbabilityMeasure (I → ℝ) |
    (∫⁻ x, ENNReal.ofReal ‖x‖ ∂(μ:Measure (I → ℝ))) ≤ B}
  have hs := tight_range S hB (fun _ h => h)
  let f := fun i => restrictProb (v i) I
  have hn : closure S ∈ u.map f := by
    change ∀ᶠ i in (u : Filter α), f i ∈ closure S
    exact hC.mono fun _ he => subset_closure he
  obtain ⟨μ,_,hμ⟩ := isCompact_iff_ultrafilter_le_nhds'.mp hs _ hn
  exact ⟨μ,hμ⟩

theorem array_limit (u : Ultrafilter α) (v : α → Measure (ι → ℝ))
    [∀ i, IsProbabilityMeasure (v i)] (hv : CoordBound u v) :
    ∃ μ : Measure (ι → ℝ), ∃ _ : IsProbabilityMeasure μ, ∀ I : Finset ι,
      Tendsto (fun i => restrictProb (v i) I) u (𝓝 (restrictProb μ I)) := by
  choose P hP using limit_finite u v hv
  let Q := fun (I : Finset ι) => (P I : Measure (I → ℝ))
  have hp : IsProjectiveMeasureFamily (α:=fun _ : ι => ℝ) Q := by
    intro I J e
    have ht := ((ProbabilityMeasure.continuous_map
      (Finset.continuous_restrict₂ (A:=fun _ : ι => ℝ) e)).tendsto (P I)).comp (hP I)
    have he : (fun i => (restrictProb (v i) I).map (Finset.restrict₂ (π:=fun _ : ι => ℝ) e)) =
        (fun i => restrictProb (v i) J) := by
      funext i
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change ((v i).map I.restrict).map (Finset.restrict₂ (π:=fun _ : ι => ℝ) e) = (v i).map J.restrict
      rw [Measure.map_map (Finset.measurable_restrict₂ _) (Finset.measurable_restrict _)]
      rfl
    change Tendsto (fun i => (restrictProb (v i) I).map (Finset.restrict₂ (π:=fun _ : ι => ℝ) e)) _
      (𝓝 ((P I).map (Finset.restrict₂ (π:=fun _ : ι => ℝ) e))) at ht
    rw [he] at ht
    exact congrArg (fun z : ProbabilityMeasure (J → ℝ) => z.toMeasure)
      (tendsto_nhds_unique (hP J) ht)
  have hQ : ∀ J, IsProbabilityMeasure (Q J) := fun J => (P J).2
  obtain ⟨μ,hμ,he⟩ := extension hp
  refine ⟨μ,hμ,fun I => ?_⟩
  rw [show restrictProb μ I = P I from ProbabilityMeasure.toMeasure_injective (he I)]
  exact hP I

end Debye.Extension
