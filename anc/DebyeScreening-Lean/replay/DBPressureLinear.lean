import DBPressureBridge

/-! Borel linearity, including identification on sets of full area. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye.Press
open Marks
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
  {q : Square} {b : Wall} {d z Z : ℝ} {ν : Law}
  {X : Ω → Probe → ℝ} {V : Ω → Weight → ℂ}

abbrev first (ν : Law) (w : Weight) := ∫ a, single w a ∂ν

lemma first_eq (ν : Law) (w : Weight) :
    first ν w = Marks.mean (fun _ : Fin 1 => true) (fun _ => w) ν := by
  simp [first,Marks.mean,obs,single,vertexProd,signed]

lemma first_int [IsProbabilityMeasure ν] (he : HasVertexExp ν) (w : Weight) :
    Integrable (single w) ν := by
  change Integrable (fun a : Sample => (a.2 w).re) ν
  simpa [vertexProd,signed] using
    (he.moment (fun _ : Fin 1 => true) (fun _ => w)).re

lemma vertex_sum (hg : GaussianBox b q d μ X) (hv : VertexLimit q d μ X V)
    (u : Weight) (c : ι → ℂ) (w : ι → Weight)
    (e : ∀ᵐ y ∂Energy.area q, u y = ∑ i, c i * w i y) :
    (fun ω => V ω u) =ᵐ[μ] fun ω => ∑ i, c i * V ω (w i) := by
  have hr : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      probeAt hv u ε = ∑ i, c i • probeAt hv (w i) ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hp : 0 < ε := hε
    have hq (v : Weight) : ⇑(probeAt hv v ε) =ᵐ[μ]
        (fun ω => regularized q d ε v (X ω)) := by
      unfold probeAt
      rw [dite_eq_left hp]
      exact MemLp.coeFn_toLp _
    apply Lp.ext
    refine (hq u).trans (EventuallyEq.trans ?_ (lp_repr_sum _ c _ (fun i => hq (w i))).symm)
    filter_upwards with ω
    let f (i : ι) (y : Plane) := w i y * phase (X ω (.circle y ε))
    have hi (i : ι) : Integrable (f i) (volume.restrict (q.core ε)) := by
      apply ((w i).bound_core q ε).norm.mono'
      · exact ((w i).meas.mul ((show Continuous phase by unfold phase;fun_prop).measurable.comp
          ((hg.2.2.1 ε hp).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
      exact ae_of_all _ fun y => by simp [f,Grid.phase_norm]
    have hsplit : (fun y => u y * phase (X ω (.circle y ε))) =ᵐ[volume.restrict (q.core ε)]
        (fun y => ∑ i, c i * f i y) := by
      have hs : q.core ε ⊆ q.inside := fun y hy => (lt_add_of_pos_right _ hp).trans
        (show ‖y-q.center‖+ε < q.radius from hy)
      filter_upwards [e.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))] with y hy
      rw [hy,Finset.sum_mul]
      simp only [f,mul_assoc]
    unfold regularized
    rw [integral_congr_ae hsplit, integral_finsetSum (f := fun i y => c i * f i y) _
      (fun i _ => (hi i).const_mul _), Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,mul_smul_comm]
  have ht : Tendsto (fun ε => ∑ i, c i • probeAt hv (w i) ε) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i, c i • (hv.2 (w i)).1.toLp _)) :=
    tendsto_finsetSum _ (fun i _ => (probeAt_tendsto hv _).const_smul _)
  have he := tendsto_nhds_unique (probeAt_tendsto hv u) (ht.congr' (hr.mono fun _ h => h.symm))
  refine (hv.2 u).1.coeFn_toLp.symm.trans ?_
  rw [he]
  exact lp_repr_sum _ c _ (fun _ => MemLp.coeFn_toLp _)

lemma finite_sum (h : FiniteLaw d z b q ν Z) (u : Weight) (c : ι → ℝ) (w : ι → Weight)
    (e : ∀ᵐ y ∂Energy.area q, u y = ∑ i, (c i:ℂ) * w i y) :
    ∀ᵐ a ∂ν, single u a = ∑ i,c i * single (w i) a := by
  obtain ⟨Ω,mΩ,μ,X,V,hg,hv,_,_,rfl⟩ := h
  refine (ae_map_iff (raw_meas hg hv).aemeasurable ?_).2 ?_
  · apply measurableSet_eq_fun <;> unfold single <;> fun_prop
  · filter_upwards [(vertex_sum hg hv u _ w e).filter_mono
      (tilted_absolutelyContinuous μ (logTilt q z V)).ae_le] with ω hω
    simp [single,rawSample,hω,Complex.re_sum]

lemma first_linear (h : FiniteLaw d z b q ν Z) (hd : 0 < d) (hd1 : d < 1)
    (u : Weight) (c : ι → ℝ) (w : ι → Weight)
    (e : ∀ᵐ y ∂Energy.area q, u y = ∑ i, (c i:ℂ) * w i y) :
    first ν u = ∑ i, c i * first ν (w i) := by
  have := h.normalized.2
  unfold first
  rw [integral_congr_ae (finite_sum h u c w e), integral_finsetSum (f:=fun i a => c i * single (w i) a) _
    (fun i _ => (first_int (h.hasExp hd hd1) (w i)).const_mul (c i))]
  simp only [integral_const_mul]

end Debye.Press
