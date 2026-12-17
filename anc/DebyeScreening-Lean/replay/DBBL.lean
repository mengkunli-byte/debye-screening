import DBBLApprox
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ProbabilityTheory
namespace Debye.GBL
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsGaussian μ]

variable {ι : Type} [Fintype ι] {a : ι → E → ℝ}
    {b : ι → E → StrongDual ℝ E} {c : ℝ} {V : ι → Set E}


lemma pow_proc {g : ι → ℝ} (h : ∀ i, 0 < g i) (c:ℝ) :
    (∏ i,g i)^c = Real.exp (c * ∑ i,Real.log (g i)) := by
  rw [Real.rpow_def_of_pos (prod_pos (fun i _ => h i)), Real.log_prod
    (fun i _ => (h i).ne'), mul_comm]

lemma smooth_BL (h : Regular a b) (hz : ZeroMean μ) (hb : Budget μ V c)
    (hc : 0 < c) (hu : ∀ i x, ∀ y ∈ V i, b i x y = 0) :
    (∫⁻ x, ENNReal.ofReal ((∏ i, a i x)^c) ∂μ) ≤
      ENNReal.ofReal ((∏ i,∫ x,a i x ∂μ)^c) := by
  have hp (i:ι) (x:E) : 0 < a i x := by
    obtain ⟨r,hr,hh⟩ := h.pos i
    exact hr.trans_le (hh x)
  have hp' (i:ι) : 0 < ∫ x,a i x ∂μ := by
    obtain ⟨r,hr,hh⟩ := h.floor μ i
    simpa [smooth,mix] using hr.trans_le (hh (Real.pi/2) 0)
  have hi : Integrable (fun x => Real.exp (c * ∑ i,Real.log (a i x))) μ := by
    obtain ⟨M,hM⟩ := (h.main μ c).bounded
    have hM' := (hM 0).1
    have h₀ : Integrable (potential μ a c 0) μ :=
      (integrable_const M).mono' hM'.cont.aestronglyMeasurable
        (.of_forall fun x => hM'.bd x)
    unfold potential at h₀
    simpa [smooth,mix] using h₀
  simp_rw [pow_proc (fun i => hp i _) c,pow_proc hp' c]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall (fun x => (Real.exp_pos _).le))]
  exact ENNReal.ofReal_le_ofReal (log_BL h hz hb hc hu)

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]

/-- Dimension-free Gaussian Hölder, including singular blocks. -/
theorem BL (hz : ZeroMean μ) (hb : Budget μ V c) (hc : 0 < c)
    (T : ι → E →L[ℝ] H) (ht : ∀ i,∀ x ∈ V i, T i x = 0) (f : ι → H → ℝ)
    (hf : ∀ i,Integrable (f i) (μ.map (T i))) (hp : ∀ i y, 0 ≤ f i y) :
    (∫⁻ x, ENNReal.ofReal ((∏ i, f i (T i x))^c) ∂μ) ≤
      ENNReal.ofReal ((∏ i,∫ y,f i y ∂μ.map (T i))^c) := by
  choose a b h1 h2 h3 h4 h5 using fun i => pull_seq (T i) (hf i) (hp i)
  let F n x := ENNReal.ofReal ((∏ i,a i n x)^c)
  let G n := ENNReal.ofReal ((∏ i,∫ x,a i n x ∂μ)^c)
  have hfg (n:ℕ) : (∫⁻ x,F n x ∂μ) ≤ G n :=
    smooth_BL (a:=fun i => a i n) (b:=fun i => b i n)
      ⟨fun i => h1 i n,fun i => h2 i n⟩ hz hb hc
      (fun i x y hy => h3 i n x y (ht i y hy))
  have hFm (n:ℕ) : Measurable (F n) := by
    apply Measurable.ennreal_ofReal
    refine (Real.continuous_rpow_const hc.le).measurable.comp
      (Finset.measurable_fun_prod _ fun i _ => ?_)
    obtain ⟨M,hM⟩ := h1 i n
    exact hM.cont.measurable
  have hGl : Tendsto G atTop
      (𝓝 (ENNReal.ofReal ((∏ i,∫ y,f i y ∂μ.map (T i))^c))) :=
    ENNReal.tendsto_ofReal ((Real.continuous_rpow_const hc.le).continuousAt.tendsto.comp
      (tendsto_finsetProd _ fun i _ => h5 i))
  refine le_trans ?_ ((lintegral_liminf_le (u:=atTop) hFm).trans
    ((liminf_le_liminf (.of_forall hfg)).trans hGl.liminf_eq.le))
  apply lintegral_mono_ae
  filter_upwards [ae_all_iff.mpr h4] with x hx
  exact (ENNReal.tendsto_ofReal ((Real.continuous_rpow_const hc.le).continuousAt.tendsto.comp
      (tendsto_finsetProd univ fun i _ => hx i))).liminf_eq.ge

theorem BL_event (hz : ZeroMean μ) (hb : Budget μ V c) (hc : 0 < c)
    (T : ι → E →L[ℝ] H) (ht : ∀ i,∀ x ∈ V i, T i x = 0) (s : ι → Set H)
    (hs : ∀ i, MeasurableSet (s i)) :
    μ.real (⋂ i,T i ⁻¹' s i) ≤ (∏ i,μ.real (T i ⁻¹' s i))^c := by
  have hh := BL hz hb hc T ht (fun i => (s i).indicator 1)
    (fun i => (integrable_const _).indicator (hs i))
    (fun i x => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  simp_rw [integral_indicator_one (hs _), Measure.real,Measure.map_apply
    (T _).continuous.measurable (hs _)] at hh
  refine ENNReal.ofReal_le_ofReal_iff
    (Real.rpow_nonneg (prod_nonneg fun i _ => measureReal_nonneg) c) |>.mp ?_
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [←lintegral_indicator_one (MeasurableSet.iInter
    (fun i => (T i).continuous.measurable (hs i)))]
  refine (lintegral_mono ?_).trans hh
  intro x
  by_cases hx : x ∈ ⋂ i,T i ⁻¹' s i
  · rw [Set.indicator_of_mem hx]
    have hv (i:ι) : T i x ∈ s i := Set.mem_iInter.mp hx i
    simp [Set.indicator_of_mem (hv _)]
  · rw [Set.indicator_of_notMem hx]
    exact bot_le

theorem BL_exp (hz : ZeroMean μ) (hb : Budget μ V c) (hc : 0 < c)
    (T : ι → E →L[ℝ] H) (ht : ∀ i,∀ x ∈ V i, T i x = 0) (f : ι → H → ℝ)
    (hf : ∀ i,Integrable (fun y => Real.exp (f i y)) (μ.map (T i)))
    (hf' : ∀ i, Measurable (f i)) :
    (∫ x,Real.exp (c * ∑ i, f i (T i x)) ∂μ) ≤
      (∏ i,∫ y,Real.exp (f i y) ∂μ.map (T i))^c := by
  have hh := BL hz hb hc T ht (fun i y => Real.exp (f i y)) hf
    (fun i y => (Real.exp_pos _).le)
  have he (x:E) : (∏ i,Real.exp (f i (T i x)))^c =
      Real.exp (c * ∑ i, f i (T i x)) := by
    rw [pow_proc (g:=fun i => Real.exp (f i (T i x))) (fun i => Real.exp_pos _) c]
    simp
  simp_rw [he] at hh
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (fun x => (Real.exp_pos _).le))
    (by apply Measurable.aestronglyMeasurable; fun_prop)]
  exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg
    (prod_nonneg (fun i _ => integral_nonneg (fun x => (Real.exp_pos _).le))) _) hh

end Debye.GBL

