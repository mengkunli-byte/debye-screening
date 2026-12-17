import DBPressureJensen
import DBActivate

/-! Remove the cutoff with a fixed Borel activity profile. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Press
open Energy Grid Contour
variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {μ : Measure Ω} {ν : Measure Ψ} {q : Square} {d a z δ : ℝ} {b : Wall}
    {X : Ω → Probe → ℝ} {Y : Ψ → Probe → ℝ}
    {V : Ω → Weight → ℂ} {W : Ψ → Weight → ℂ}

def clip (q : Square) (g : Plane → ℝ) (hm : Measurable g)
    (hb : ∀ x, |g x| ≤ 2) : Weight where
  toFun := q.inside.indicator (fun x => (g x : ℂ))
  bdd := by
    refine ⟨2, fun x => ?_⟩
    by_cases h : x ∈ q.inside
    · rw [indicator_of_mem h,Complex.norm_real,Real.norm_eq_abs]
      exact hb x
    · rw [indicator_of_notMem h,norm_zero]; norm_num
  meas := (Complex.continuous_ofReal.measurable.comp hm).indicator (inside_meas q)
  compact := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q.center q.radius) ?_
    intro x h
    rw [Metric.mem_closedBall,dist_eq_norm]
    by_contra! he
    exact h (indicator_of_notMem (s:=q.inside) (a:=x) (not_lt_of_ge he.le) (fun x => (g x : ℂ)))

def zfun (ν : Law) (z : ℝ) (w : Weight) :=
  ∫ a,Real.exp (perturbVertex z w a) ∂ν

lemma zfun_limit (hg : GaussianBox b q d μ X) (hv : VertexLimit q d μ X V)
    (hd : 0 < d) (hd1 : d < 1) (z : ℝ) (w : Weight) :
    Tendsto (fun i => zfun (cutLaw q d (smallRadius i) μ X) z w) atTop
      (𝓝 (zfun (μ.map (rawSample X V)) z w)) := by
  have hi : ∀ i, IsProbabilityMeasure (cutLaw q d (smallRadius i) μ X) :=
    fun i => hg.cut_prob (smallRadius_pos i)
  have := hg.raw_prob hv
  have hu := hg.cut_uniform hd hd1
  have h : Grid.MixedLimit atTop (fun i => cutLaw q d (smallRadius i) μ X)
      (μ.map (rawSample X V)) :=
    fun c f s w => (hg.mixed_cut_all hv hu c f s w).comp smallRadius_tendsto
  apply h.normalizer z w (hg.raw_exp hv hd hd1) (fun _ => hg.cut_exp (smallRadius_pos _))
  intro v t ht
  obtain ⟨C,hC⟩ := hu v t ht
  exact ⟨C,smallRadius_tendsto.eventually hC⟩

lemma zfun_cut (hg : GaussianBox b q d μ X) (ha : 0 < a) (z : ℝ)
    (w : Weight) (g : Plane → ℝ) (he : ∀ x ∈ q.inside, w x = (g x:ℂ)) :
    zfun (cutLaw q d a μ X) z w =
      ∫ ω,Real.exp (∫ x in q.core a, (z*a^(-d)) * (g x * Real.cos (X ω (.circle x a)))) ∂μ := by
  rw [zfun,cutLaw,integral_map (hg.cut_meas ha).aemeasurable
    (perturbVertex_meas z w).exp.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  let f (y : Plane) := w y * phase (X ω (.circle y a))
  have hr : IntegrableOn f (q.core a) := by
    refine (w.bound_core q a).norm.mono' ?_ (ae_of_all _ fun y => by simp [f,phase_norm])
    exact (w.meas.mul ((show Continuous phase by unfold phase;fun_prop).measurable.comp
      ((hg.2.2.1 a ha).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
  change Real.exp (z * (regularized q d a w (X ω)).re) = _
  rw [regularized,Complex.smul_re,smul_eq_mul,←mul_assoc,
    show (∫ y in q.core a,f y).re = ∫ y in q.core a,(f y).re from (integral_re hr).symm,
    ←integral_const_mul]
  congr 1
  apply setIntegral_congr_fun (core_meas q a)
  intro x hx
  have hi : x ∈ q.inside := (lt_add_of_pos_right _ ha).trans
    (show ‖x-q.center‖+a < q.radius from hx)
  simp [f,he x hi,phase,Complex.mul_re,Complex.exp_re]

def Small (q : Square) (w : Weight) (δ : ℝ) :=
  Marks.Positive w ∧ (∀ x, (w x).re ≤ 2) ∧ (∫ x in q.inside,(w x).re) ≤ δ

theorem minorize_raw (hd : 0 < d) (hd1 : d < 1)
    (hx : GaussianBox .D q d μ X) (hy : GaussianBox .N q d ν Y)
    (hv : VertexLimit q d μ X V) (hw : VertexLimit q d ν Y W) (hδ : 0 < δ) :
    ∃ (p : ℝ) (w v : Weight), 0 < p ∧ Small q w δ ∧
      (∀ x, v x + w x = q.window x) ∧
      ∀ z : ℝ, p * zfun (μ.map (rawSample X V)) z v ≤ zfun (ν.map (rawSample Y W)) z q.window := by
  obtain ⟨ρ,T,_,hm,hc⟩ := couple hd hx hy
  obtain ⟨κ,p,g,hg⟩ := condition (area q) ρ hm hδ
  let w := clip q g hg.meas (fun x => by rw [abs_of_nonneg (hg.bdd x).1]; exact (hg.bdd x).2)
  let v := clip q (fun x => 1 - g x) (measurable_const.sub hg.meas)
    (fun x => by rw [abs_le]; constructor <;> linarith [(hg.bdd x).1,(hg.bdd x).2])
  have ew (x) (h : x ∈ q.inside) : w x = (g x:ℂ) := indicator_of_mem h (fun x => (g x:ℂ))
  have ev (x) (h : x ∈ q.inside) : v x = ((1 - g x : ℝ):ℂ) := indicator_of_mem h (fun x => ((1-g x:ℝ):ℂ))
  refine ⟨p,w,v,hg.pos,⟨?_,?_,?_⟩,?_,?_⟩
  · intro x
    by_cases h : x ∈ q.inside
    · simp only [ew x h,Complex.ofReal_im,Complex.ofReal_re,true_and]
      exact (hg.bdd x).1
    · simp [w,clip,h]
  · intro x
    by_cases h : x ∈ q.inside
    · rw [ew x h,Complex.ofReal_re]; exact (hg.bdd x).2
    · simp [w,clip,h]
  · refine le_trans (le_of_eq ?_) hg.cost
    exact setIntegral_congr_fun (inside_meas q) fun x h => by rw [ew x h,Complex.ofReal_re]
  · intro x
    by_cases h : x ∈ q.inside
    · rw [ew x h,ev x h]; simp [Square.window,h]
    · simp [Square.window,w,v,clip,h]
  intro z
  apply le_of_tendsto_of_tendsto ((zfun_limit hx hv hd hd1 z v).const_mul p)
    (zfun_limit hy hw hd hd1 z q.window)
  filter_upwards with i
  have ha := smallRadius_pos i
  rw [zfun_cut hx ha z v _ ev,zfun_cut hy ha z q.window (fun _ => 1)
    (by intro x h; simp [Square.window,h])]
  simp only [one_mul]
  exact cutoff_comparison hx hy hm hc hg ha _

end Debye.Press
