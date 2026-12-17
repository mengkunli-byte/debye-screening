import DBCircle

/-! L² regularization convergence gives convergence on joint finite
windows, without any global separability assumption on the mark space. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye

theorem tendstoInMeasure_vector {Ω I ι E : Type} [PseudoMetricSpace E] [MeasurableSpace Ω] {m : Measure Ω}
    [IsFiniteMeasure m] [Fintype I] {X : ι → Ω → I → E} {Y : Ω → I → E} {l : Filter ι}
    (h : ∀ i, TendstoInMeasure m (fun n a => X n a i) l (fun a => Y a i)) :
    TendstoInMeasure m X l Y := by
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε hε
  let E (i : I) (n : ι) := {a | ε ≤ dist (X n a i) (Y a i)}
  refine squeeze_zero (fun _ => measureReal_nonneg)
    (g := fun n => ∑ i : I, m.real (E i n)) ?_ ?_
  · intro n
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_biUnion_finset_le Finset.univ (fun i => E i n))
    intro a ha
    change ε ≤ dist (X n a) (Y a) at ha
    by_contra hn
    apply not_lt.mpr ha
    apply (dist_pi_lt_iff hε).mpr
    intro i
    exact lt_of_not_ge fun he =>
      hn (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,he⟩)
  · simpa [E] using tendsto_finsetSum Finset.univ
      (fun i _ => tendstoInMeasure_iff_measureReal_dist.mp (h i) ε hε)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {b : Wall} {q : Square}
  {d : ℝ} {X : Ω → Probe → ℝ} {V : Ω → Weight → ℂ}

theorem VertexLimit.in_measure (hv : VertexLimit q d μ X V) (w : Weight) :
    TendstoInMeasure μ (fun ε a => regularized q d ε w (X a)) (𝓝[>] 0) (fun a => V a w) := by
  refine (tendstoInMeasure_of_tendsto_Lp (Marks.probeAt_tendsto hv w)).congr' ?_
    (hv.2 w).1.coeFn_toLp
  filter_upwards [self_mem_nhdsWithin] with ε he
  simp only [Marks.probeAt,dite_eq_left (show 0 < ε from he)]
  exact ((hv.2 w).2.1 ε he).coeFn_toLp

theorem GaussianBox.joint_cut (hg : GaussianBox b q d μ X) (hv : VertexLimit q d μ X V) :
    JointAlong (𝓝[>] (0:ℝ)) (fun ε => cutLaw q d ε μ X) (μ.map (rawSample X V)) .D := by
  have := hg.1
  intro n k f w _ G hG hb
  obtain ⟨C,hC⟩ := hb
  let F := G ∘ finiteView f w
  have hF : Measurable F := hG.measurable.comp (measurable_view f w)
  rw [integral_map (raw_meas hg hv).aemeasurable
    (show Measurable (fun x => G (finiteView f w x)) from hF).aestronglyMeasurable]
  refine Tendsto.congr'
    (f₁:=fun ε => ∫ a, F (cut q d ε (X a)) ∂μ) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact (integral_map (hg.cut_meas he).aemeasurable hF.aestronglyMeasurable).symm
  apply tendsto_of_subseq_tendsto
  intro u hu
  have hn : TendstoInMeasure μ (fun j a i => regularized q d (u j) (w i) (X a))
      atTop (fun a i => V a (w i)) :=
    tendstoInMeasure_vector fun i => (hv.in_measure (w i)).comp hu
  obtain ⟨s,hs,hss⟩ := hn.exists_seq_tendsto_ae
  refine ⟨s, ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [(hu.comp hs.tendsto_atTop).eventually self_mem_nhdsWithin] with i hi
    exact (hF.comp (hg.cut_meas hi)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs]; exact hC _
  · filter_upwards [hss] with a ha
    exact (hG.tendsto (finiteView f w (rawSample X V a))).comp
      (tendsto_const_nhds.prodMk_nhds ha)

/-- A concrete positive cofinal choice is useful for typeclass arguments
which ask for probabilities even on the initial part of the index set. -/
def smallRadius (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
lemma smallRadius_pos (i : ℕ) : 0 < smallRadius i := by unfold smallRadius; positivity
lemma smallRadius_tendsto : Tendsto smallRadius atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall smallRadius_pos⟩

theorem GaussianBox.mixed_cut (hg : GaussianBox b q d μ X) (hv : VertexLimit q d μ X V)
    (hu : UniformVertexExp (fun ε => cutLaw q d ε μ X) (𝓝[>] 0)) :
    MixedLimit atTop (fun i => cutLaw q d (smallRadius i) μ X) (μ.map (rawSample X V)) .D := by
  have hi : ∀ i, IsProbabilityMeasure (cutLaw q d (smallRadius i) μ X) :=
    fun i => hg.cut_prob (smallRadius_pos i)
  have := hg.raw_prob hv
  have h : JointAlong atTop (fun i => cutLaw q d (smallRadius i) μ X)
      (μ.map (rawSample X V)) .D :=
    fun n k f w hf G hc hb => (hg.joint_cut hv n k f w hf G hc hb).comp smallRadius_tendsto
  exact h.mixed fun w t ht => by
    obtain ⟨C,hC⟩ := hu w t ht
    exact ⟨C,smallRadius_tendsto.eventually hC⟩

end Debye
