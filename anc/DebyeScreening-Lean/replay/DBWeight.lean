import DBProbe
import DBMoments
import Mathlib.MeasureTheory.Function.L2Space
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Marks

abbrev Tag := Bool × Bool

def component (t : Tag) (z : ℂ) : ℝ :=
  max ((if t.1 then z.im else z.re) * (if t.2 then -1 else 1)) 0

def coeff (t : Tag) : ℂ :=
  (if t.1 then Complex.I else 1) * (if t.2 then -1 else 1)

theorem component_bound (t : Tag) (z : ℂ) :
    ‖(component t z : ℂ)‖ ≤ ‖z‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  apply max_le _ (norm_nonneg _)
  have h1 := abs_le.mp (Complex.abs_re_le_norm z)
  have h2 := abs_le.mp (Complex.abs_im_le_norm z)
  split_ifs <;> linarith

def part (t : Tag) (w : Weight) : Weight where
  toFun := fun x => ↑(component t (w x))
  bdd := by
    obtain ⟨C,hC⟩ := w.bdd
    exact ⟨C, fun x => (component_bound _ _).trans (hC _)⟩
  meas := by
    have hw := w.meas
    unfold component
    split_ifs <;> fun_prop
  compact := by
    refine HasCompactSupport.of_support_subset_isCompact w.compact ?_
    apply Set.Subset.trans _ (subset_tsupport _)
    intro x hx
    change w x ≠ 0
    intro he
    apply hx
    simp [component, he]

theorem part_positive (t : Tag) (w : Weight) : Positive (part t w) := by
  intro x
  exact ⟨Complex.ofReal_im _, le_max_right _ _⟩

theorem split_sum (w : Weight) (x : Plane) :
    ∑ i : Tag, coeff i * part i w x = w x := by
  have h (a : ℝ) : -max (-a) 0 + max a 0 = a := by
    by_cases ha : 0 ≤ a
    · rw [max_eq_right (neg_nonpos.mpr ha),max_eq_left ha]
      ring
    rw [max_eq_right (le_of_not_ge ha),max_eq_left (neg_nonneg.mpr (le_of_not_ge ha))]
    ring
  rw [Fintype.sum_prod_type]
  apply Complex.ext <;> simp [coeff,part,component,Complex.mul_re,Complex.mul_im]
  all_goals linarith [h (w x).re,h (w x).im]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Probe → ℝ} {V : Ω → Weight → ℂ} {q : Square} {d : ℝ}

lemma repr_diff_norm {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def]
  change (∫ x, inner ℝ ((hf.toLp f - hg.toLp g) x) ((hf.toLp f - hg.toLp g) x) ∂μ) = _
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
    with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq]

def probeAt (hv : VertexLimit q d μ X V) (w : Weight) (ε : ℝ) : Lp ℂ 2 μ :=
  if he : 0 < ε then ((hv.2 w).2.1 _ he).toLp _ else 0

theorem probeAt_tendsto (hv : VertexLimit q d μ X V) (w : Weight) :
    Tendsto (probeAt hv w) (𝓝[>] (0 : ℝ)) (𝓝 ((hv.2 w).1.toLp _)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (Real.continuous_sqrt.tendsto _).comp (hv.2 w).2.2
  rw [Real.sqrt_zero] at ht
  apply Tendsto.congr' _ ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  rw [Function.comp_apply, probeAt, dite_eq_left hp, ← repr_diff_norm ((hv.2 w).2.1 ε hp) (hv.2 w).1,
    Real.sqrt_sq (norm_nonneg _)]

theorem regularized_linear {ε : ℝ} (he : 0 < ε)
    (ω : Probe → ℝ) (hw : Measurable (fun y : Plane => ω (.circle y ε)))
    (w : Weight) :
    regularized q d ε w ω = ∑ i : Tag, coeff i * regularized q d ε (part i w) ω := by
  have ht : volume (q.core ε) ≠ ⊤ := by
    have hs : q.core ε ⊆ Metric.closedBall q.center q.radius := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      change ‖z - q.center‖ + ε < q.radius at hz
      linarith
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hs)
      (isCompact_closedBall _ _).measure_lt_top)
  let f (i : Tag) (y : Plane) := part i w y * phase (ω (.circle y ε))
  have hi (i : Tag) : Integrable (f i) (volume.restrict (q.core ε)) := by
    have hm : Measurable (f i) := by
      apply Measurable.mul (part i w).meas
      unfold phase
      exact (measurable_const.mul hw.complex_ofReal).cexp
    obtain ⟨C,hC⟩ := (part i w).bdd
    apply Measure.integrableOn_of_bounded ht hm.aestronglyMeasurable (M := C)
    filter_upwards with x
    simpa [f, norm_mul, phase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I] using hC x
  have hsplit : (fun y : Plane => w y * phase (ω (.circle y ε))) =
      (fun y => ∑ i : Tag, coeff i * f i y) := by
    funext y
    conv_lhs => rw [← split_sum w y, Finset.sum_mul]
    simp only [f, mul_assoc]
  unfold regularized
  rw [hsplit, integral_finsetSum (f := fun i y => coeff i * f i y) _
    (fun i _ => (hi i).const_mul _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, mul_smul_comm]

theorem lp_repr_sum {ι : Type} [Fintype ι] (f : ι → Lp ℂ 2 μ)
    (c : ι → ℂ) (F : ι → Ω → ℂ) (h : ∀ i, ⇑(f i) =ᵐ[μ] F i) :
    ⇑(∑ i, c i • f i) =ᵐ[μ] fun ω => ∑ i, c i * F i ω := by
  have hs : ∀ᵐ ω ∂μ, ∀ i, (c i • f i : Lp ℂ 2 μ) ω = c i * F i ω := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_smul (c i) (f i), h i] with ω hω he
    rw [hω, Pi.smul_apply,he,smul_eq_mul]
  filter_upwards [hs,Lp.coeFn_finsetSum Finset.univ (fun i => c i • f i)] with ω h1 h2
  rw [h2,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => h1 i)

theorem vertex_linear {b : Wall} (hg : GaussianBox b q d μ X) (hv : VertexLimit q d μ X V)
    (w : Weight) : (fun ω => V ω w) =ᵐ[μ] fun ω => ∑ i, coeff i * V ω (part i w) := by
  have hr : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      probeAt hv w ε = ∑ i : Tag, coeff i • probeAt hv (part i w) ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hp : 0 < ε := hε
    have hq (u : Weight) : ⇑(probeAt hv u ε) =ᵐ[μ]
        (fun ω => regularized q d ε u (X ω)) := by
      unfold probeAt
      rw [dite_eq_left hp]
      exact MemLp.coeFn_toLp _
    apply Lp.ext
    refine (hq w).trans (EventuallyEq.trans ?_ (lp_repr_sum _ coeff _ (fun i => hq (part i w))).symm)
    filter_upwards with ω
    exact regularized_linear hp _ ((hg.2.2.1 _ hp).comp
      (measurable_const.prodMk measurable_id)) w
  have ht : Tendsto (fun ε => ∑ i : Tag, coeff i • probeAt hv (part i w) ε) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i : Tag, coeff i • (hv.2 (part i w)).1.toLp _)) :=
    tendsto_finsetSum _ (fun i _ => (probeAt_tendsto hv _).const_smul _)
  have he := tendsto_nhds_unique (probeAt_tendsto hv w) (ht.congr' (hr.mono fun _ h => h.symm))
  refine (hv.2 w).1.coeFn_toLp.symm.trans ?_
  rw [he]
  exact lp_repr_sum _ coeff _ (fun _ => MemLp.coeFn_toLp _)

theorem finite_linear {b : Wall} {ν : Law} {z Z : ℝ} (h : FiniteLaw d z b q ν Z)
    (w : Weight) : ∀ᵐ a ∂ν, a.2 w = ∑ i : Tag, coeff i * a.2 (part i w) := by
  obtain ⟨Ω,mΩ,μ,X,V,hg,hv,_,_,rfl⟩ := h
  have hs : Measurable (rawSample X V) := by
    apply Measurable.prodMk _ hv.1
    exact Measurable.of_eval (fun f => (measurable_pi_apply (Probe.test f)).comp hg.2.1)
  refine (ae_map_iff hs.aemeasurable ?_).2 ?_
  · apply measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd)
    exact Finset.measurable_sum _ fun _ _ =>
      measurable_const.mul ((measurable_pi_apply _).comp measurable_snd)
  · exact (vertex_linear hg hv w).filter_mono (tilted_absolutelyContinuous μ _).ae_le

theorem signed_distribute (s : Bool) (z w : Tag → ℂ) :
    signed (∑ i, z i * w i) s = ∑ i, signed (z i) s * signed (w i) s := by
  cases s <;> simp [signed, star_sum, star_mul, mul_comm]

variable {ν : Wall → Square → Law} {Z : Wall → Square → ℝ} {z : ℝ}
  {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight)

theorem Data.expand (hd : Data ν)
    (hf : ∀ b q, FiniteLaw d z b q (ν b q) (Z b q)) (q : Square) (b : Wall) :
    (∫ a, vertexProd s w a ∂ν b q) = ∑ t : Fin k → Tag,
      (∏ i, signed (coeff (t i)) (s i)) *
      ∫ a, vertexProd s (fun i => part (t i) (w i)) a ∂ν b q := by
  let L (t : Fin k → Tag) := ∏ i, signed (coeff (t i)) (s i)
  let F (t : Fin k → Tag) := vertexProd s (fun i => part (t i) (w i))
  have he : vertexProd s w =ᵐ[ν b q] fun a => ∑ t, L t * F t a := by
    filter_upwards [ae_all_iff.mpr (fun i => finite_linear (hf b q) (w i))] with a h
    have hp : vertexProd s w a = ∏ i : Fin k, ∑ j : Tag,
        signed (coeff j) (s i) * signed (a.2 (part j (w i))) (s i) := by
      unfold vertexProd
      apply Finset.prod_congr rfl
      intro i _
      rw [h i]
      exact signed_distribute _ _ (fun j => a.2 (part j (w i)))
    rw [hp, Finset.prod_univ_sum]
    simp [L, F, vertexProd, Finset.prod_mul_distrib]
  rw [integral_congr_ae he, integral_finsetSum (f := fun t a => L t * F t a) _
    (fun t _ => (hd.moment s (fun i => part (t i) (w i)) q b).const_mul (L t))]
  exact Finset.sum_congr rfl fun t _ => integral_const_mul _ _

theorem Data.signed_limit [∀ b q, IsProbabilityMeasure (ν b q)]
    (hd : Data ν) (hf : ∀ b q, FiniteLaw d z b q (ν b q) (Z b q)) :
    ∃ c : ℂ, ∀ b : Wall, Tendsto (fun q => ∫ a, vertexProd s w a ∂ν b q)
      Square.exhaust (𝓝 c) := by
  choose L hL using fun t : Fin k → Tag =>
    hd.limit_pos s (fun i => part (t i) (w i)) (fun _ => part_positive _ _)
  refine ⟨∑ t : Fin k → Tag, (∏ i, signed (coeff (t i)) (s i)) * L t, fun b => ?_⟩
  simp_rw [hd.expand s w hf]
  exact tendsto_finsetSum _ (fun t _ => (hL t b).const_mul _)

end Debye.Marks

