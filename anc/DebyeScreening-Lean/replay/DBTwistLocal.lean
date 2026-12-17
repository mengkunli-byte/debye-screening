import DBSourcePoly

/-! The apparent global tilt leaves only two compactly supported residual
weights when the test support lies in the box. This equality holds on
the actual UV-limit vertex sample, not only after taking expectations. -/
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate
noncomputable section
namespace Debye
open Grid

def residue (f : Test) (s : Bool) : Weight where
  toFun y := (Real.exp (-charge s * f.1 y) : ℂ) - 1
  bdd := by
    obtain ⟨C,hC⟩ := f.2.2.exists_bound_of_continuous f.2.1.continuous
    refine ⟨Real.exp C+1,fun y => ?_⟩
    refine (norm_sub_le _ _).trans (add_le_add ?_ norm_one.le)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    have := hC y
    rw [Real.norm_eq_abs] at this
    cases s <;> simp [charge] <;> linarith [abs_le.mp this]
  meas := (show Continuous (fun y => (Real.exp (-charge s * f.1 y) : ℂ) - 1) by
    have := f.2.1.continuous;fun_prop).measurable
  compact := by
    refine HasCompactSupport.of_support_subset_isCompact f.2.2 ?_
    intro y hy
    by_contra hn
    exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
  {V : Ω → Weight → ℂ} {Q : Square} {d ε : ℝ} {b : Wall} {f : Test}

theorem GaussianBox.vertex_add (hg : GaussianBox b Q d μ X)
    (hv : VertexLimit Q d μ X V) {u v w : Weight} (h : ∀ y, u y = v y + w y) :
    ∀ᵐ a ∂μ.map (rawSample X V), a.2 u = a.2 v + a.2 w := by
  have := hg.1
  refine (ae_map_iff (raw_meas hg hv).aemeasurable (measurableSet_eq_fun
    ((measurable_pi_apply _).comp measurable_snd)
    (((measurable_pi_apply _).comp measurable_snd).add
      ((measurable_pi_apply _).comp measurable_snd)))).2 ?_
  let T : Fin 3 → Weight := ![u,v,w]
  have hT : TendstoInMeasure μ (fun j a i => regularized Q d (smallRadius j) (T i) (X a))
      atTop (fun a i => V a (T i)) :=
    tendstoInMeasure_vector fun i => (hv.in_measure (T i)).comp smallRadius_tendsto
  obtain ⟨r,hr,hR⟩ := hT.exists_seq_tendsto_ae
  filter_upwards [hR] with a ha
  have hp := tendsto_pi_nhds.mp ha
  change V a u = V a v + V a w
  apply tendsto_nhds_unique (hp 0)
  refine ((hp 1).add (hp 2)).congr' (Eventually.of_forall (fun i => ?_))
  let e := smallRadius (r i)
  have hi (g : Weight) : Integrable (fun y => g y * phase (X a (.circle y e)))
      (volume.restrict (Q.core e)) := by
    have hm := (hg.2.2.1 e (smallRadius_pos _)).comp
      (measurable_const (a:=a) |>.prodMk measurable_id)
    exact (g.bound_core Q e).norm.mono' (g.meas.mul
      ((show Continuous phase by unfold phase;fun_prop).measurable.comp hm)).aestronglyMeasurable
      (ae_of_all _ fun y => by simp [phase_norm])
  change regularized Q d e v (X a)+regularized Q d e w (X a)=regularized Q d e u (X a)
  simp_rw [regularized,h,add_mul,integral_add (hi v) (hi w),smul_add]

lemma lift_residue (hf : tsupport f.1 ⊆ Q.inside) (s : Bool) (y : Plane) :
    liftWeight f s Q.window y = Q.window y + residue f s y := by
  by_cases h : y ∈ Q.inside
  · simp [liftWeight,Square.window,residue,h]
  · have he : f.1 y = 0 := image_eq_zero_of_notMem_tsupport (fun h' => h (hf h'))
    simp [liftWeight,Square.window,residue,h,he]

theorem GaussianBox.twist_local (hg : GaussianBox b Q d μ X)
    (hv : VertexLimit Q d μ X V) (hf : tsupport f.1 ⊆ Q.inside) (z : ℝ) :
    ∀ᵐ a ∂μ.map (rawSample X V),
      twist z (liftWeight f true Q.window) (liftWeight f false Q.window) a =
      (perturbVertex z Q.window a:ℂ) + twist z (residue f true) (residue f false) a := by
  filter_upwards [hg.vertex_add hv (lift_residue hf true),
    hg.vertex_add hv (lift_residue hf false)] with a ht hm
  rw [← twist_eq]
  simp only [twist,ht,hm,map_add]
  ring

end Debye
