import DBLogLinear

/-! The circle functional is bounded by the local H¹ norm.
We use the radial derivative of r²(2c(u-m)-c²), then select c after
averaging over angles. In particular the bound works for arbitrary m. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Radial

variable {x : Plane} {a : ℝ} {q : Square}

lemma polar_disk (x : Plane) (ha : 0 < a) (F : Plane → ℝ) (hc : Continuous F) :
    IntegrableOn (fun θ => ∫ r in (0:ℝ)..a, r * F (pt x r θ))
      (Ioc (-Real.pi) Real.pi) ∧
    (∫ y in {y | sep y x ≤ a}, F y) =
      ∫ θ in -Real.pi..Real.pi, ∫ r in (0:ℝ)..a, r * F (pt x r θ) := by
  let I := Ioo (-Real.pi) Real.pi
  let G := fun p : Plane => p.1 * F (pt x p.1 p.2)
  have hg : Continuous G := continuous_fst.mul (hc.comp (by unfold pt; fun_prop))
  have hi : IntegrableOn G (Ioc 0 a ×ˢ I) (volume.prod volume) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have he : (∫ y in {y | sep y x ≤ a}, F y) =
      ∫ p in Ioc 0 a ×ˢ I, G p ∂volume.prod volume := by
    rw [← integral_indicator (measurableSet_le (sep_cont x).measurable measurable_const),
      ← integral_add_left_eq_self _ x, ← integral_comp_polarCoord_symm,
      Measure.volume_eq_prod ℝ ℝ]
    have hj : Ioc 0 a ×ˢ I ⊆ polarCoord.target := fun _ hp => ⟨hp.1.1,hp.2⟩
    rw [← Measure.restrict_restrict_of_subset hj,
      ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    have hp' : 0 < p.1 := hp.1
    have hθ : p.2 ∈ I := hp.2
    change p.1 • ({y | sep y x ≤ a}.indicator F (x + polarCoord.symm p)) = (Ioc 0 a ×ˢ I).indicator G p
    by_cases h : p.1 ≤ a
    · have h1 : x + polarCoord.symm p ∈ {y | sep y x ≤ a} := (sep_pol x p hp').trans_le h
      have h2 : p ∈ Ioc (0:ℝ) a ×ˢ I := ⟨⟨hp',h⟩,hθ⟩
      rw [indicator_of_mem h1,indicator_of_mem h2]
      rfl
    · have h1 : x + polarCoord.symm p ∉ {y | sep y x ≤ a} :=
        fun hs => h ((sep_pol x p hp').symm.trans_le hs)
      have h2 : p ∉ Ioc (0:ℝ) a ×ˢ I := fun hs => h hs.1.2
      rw [indicator_of_notMem h1,indicator_of_notMem h2,smul_zero]
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi
  rw [he, ← Measure.prod_restrict,integral_prod_symm _ hi,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have ht := hi.integral_prod_right
  simp only [I, G, Measure.restrict_congr_set (Ioo_ae_eq_Ioc
    (μ:=volume) (a:=-Real.pi) (b:=Real.pi)),intervalIntegral.integral_of_le ha.le,
      IntegrableOn] at ht ⊢
  exact ⟨ht,trivial⟩

lemma ray_sq (x : Plane) (u : Test) (r θ : ℝ) :
    ray x u.1 r θ ^ 2 ≤ dot u.1 u.1 (pt x r θ) := by
  rw [ray,dir_expand,dot]
  generalize fderiv ℝ u.1 (pt x r θ) (1,0) = A
  generalize fderiv ℝ u.1 (pt x r θ) (0,1) = B
  linarith only [congrArg (fun t => t * (A^2+B^2)) (Real.sin_sq_add_cos_sq θ),
    sq_nonneg (Real.sin θ * A - Real.cos θ * B)]

lemma disk_ray (x : Plane) (ha : 0 < a) (u : Test) (m c θ : ℝ) :
    a^2 * (2*c*(u.1 (pt x a θ)-m)-c^2) ≤
    ∫ r in (0:ℝ)..a, r * (4*(u.1 (pt x r θ)-m)^2+a^2*dot u.1 u.1 (pt x r θ)) := by
  let f := fun r : ℝ => r^2 * (2*c*(u.1 (pt x r θ)-m)-c^2)
  let g := fun r : ℝ => 2*r*(2*c*(u.1 (pt x r θ)-m)-c^2)+r^2*(2*c*ray x u.1 r θ)
  have hd (r : ℝ) : HasDerivAt f (g r) r := by
    simpa [f,g] using! ((hasDerivAt_id' r).pow 2).mul
      ((((ray_at x u r θ).sub_const m).const_mul (2*c)).sub_const (c^2))
  have hc : Continuous (fun r => u.1 (pt x r θ)) :=
    u.2.1.continuous.comp (by unfold pt; fun_prop)
  have hr : Continuous (fun r => ray x u.1 r θ) :=
    (ray_cont x u).comp (continuous_id.prodMk continuous_const)
  have hi : IntervalIntegrable g volume 0 a :=
    (show Continuous g from ((continuous_const.mul continuous_id).mul
      ((continuous_const.mul (hc.sub continuous_const)).sub continuous_const)).add
        ((continuous_id.pow 2).mul (continuous_const.mul hr))).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi
  simp only [f,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,sub_zero] at he
  rw [← he]
  have hv (e : Plane) : Continuous (fun r => fderiv ℝ u.1 (pt x r θ) e) :=
    ((u.2.1.continuous_fderiv (by simp)).comp
      (show Continuous (fun r => pt x r θ) by unfold pt; fun_prop)).clm_apply continuous_const
  apply intervalIntegral.integral_mono_on ha.le hi
    ((continuous_id.mul ((continuous_const.mul ((hc.sub continuous_const).pow 2)).add
      (continuous_const.mul (((hv (1,0)).mul (hv (1,0))).add
        ((hv (0,1)).mul (hv (0,1))))))).intervalIntegrable _ _)
  intro r h
  have h1 := mul_le_mul_of_nonneg_left (ray_sq x u r θ) (sq_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 h.2 2)
    (sq_nonneg (ray x u.1 r θ))
  change _ ≤ r * (4*(u.1 (pt x r θ)-m)^2+a^2*dot u.1 u.1 (pt x r θ))
  dsimp only [g]
  have aux : 4*c*(u.1 (pt x r θ)-m)-2*c^2+2*c*r*ray x u.1 r θ ≤
       4*(u.1 (pt x r θ)-m)^2+a^2*dot u.1 u.1 (pt x r θ) := by
    linarith only [h1,h2,sq_nonneg (2*(u.1 (pt x r θ)-m)-c),
      sq_nonneg (c-r*ray x u.1 r θ)]
  linarith only [mul_le_mul_of_nonneg_left aux h.1]

lemma dot_self_cont (u : Test) : Continuous (dot u.1 u.1) := by
  have h (e : Plane) : Continuous (fun y => fderiv ℝ u.1 y e) :=
    (u.2.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((h (1,0)).mul (h (1,0))).add ((h (0,1)).mul (h (0,1)))

lemma dot_nonneg (u : Plane → ℝ) (y : Plane) : 0 ≤ dot u u y := by
  unfold dot
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma mean_disk (x : Plane) (ha : 0 < a) (u : Test) (m : ℝ) :
    2 * Real.pi * a^2 * (mean x a u.1 - m)^2 ≤
    ∫ y in {y | sep y x ≤ a}, 4*(u.1 y-m)^2+a^2*dot u.1 u.1 y := by
  let c := mean x a u.1 - m
  have h := polar_disk x ha (fun y => 4*(u.1 y-m)^2+a^2*dot u.1 u.1 y)
    ((continuous_const.mul ((u.2.1.continuous.sub continuous_const).pow 2)).add
      (continuous_const.mul (dot_self_cont u)))
  rw [h.2]
  have hp : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hc : Continuous (fun θ => u.1 (pt x a θ)) :=
    u.2.1.continuous.comp (by unfold pt; fun_prop)
  have hg : Continuous (fun θ => a^2*(2*c*(u.1 (pt x a θ)-m)-c^2)) :=
    continuous_const.mul ((continuous_const.mul (hc.sub continuous_const)).sub continuous_const)
  have hsub : Continuous (fun θ => u.1 (pt x a θ)-m) := hc.sub continuous_const
  have he : (∫ θ in -Real.pi..Real.pi, a^2*(2*c*(u.1 (pt x a θ)-m)-c^2)) =
      2 * Real.pi * a^2 * (mean x a u.1 - m)^2 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((show Continuous (fun θ => 2*c*(u.1 (pt x a θ)-m)) from continuous_const.mul hsub).intervalIntegrable _ _)
        intervalIntegrable_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,intervalIntegral.integral_const,
      smul_eq_mul,smul_eq_mul,← mean_eq]
    dsimp [c]
    ring
  rw [← he,intervalIntegral.integral_of_le hp,intervalIntegral.integral_of_le hp]
  exact integral_mono ((hg.intervalIntegrable _ _).1) h.1 (fun θ => disk_ray x ha u m c θ)

theorem mean_bound (ha : 0 < a) (hx : x ∈ q.core a) : ∃ C : ℝ, 0 < C ∧
    ∀ (u : Test) (m : ℝ), (mean x a u.1 - m)^2 ≤
      C * ((∫ y in q.inside, (u.1 y-m)^2) + energy 1 q.inside u) := by
  let K := stiffness 1
  have hk : 0 < K := by unfold K stiffness; positivity
  refine ⟨(4+a^2/K)/(2*Real.pi*a^2), by positivity, fun u m => ?_⟩
  have hs : {y | sep y x ≤ a} ⊆ q.inside := by
    intro y hy
    change ‖x - q.center‖ + a < q.radius at hx
    change ‖y - q.center‖ < q.radius
    rw [← dist_eq_norm] at hx ⊢
    linarith only [hx, (sep_ge y x).trans hy,dist_triangle y x q.center]
  have hc : Continuous (fun y => (u.1 y-m)^2) := (u.2.1.continuous.sub continuous_const).pow 2
  have hi : IntegrableOn (fun y => (u.1 y-m)^2) q.inside := by
    apply (hc.continuousOn.integrableOn_compact (isCompact_closedBall q.center q.radius)).mono_set
    intro y (h : ‖y - q.center‖ < q.radius)
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact h.le
  have hj : IntegrableOn (dot u.1 u.1) q.inside := (dot_int u u).integrableOn
  have hr : 0 < 2*Real.pi*a^2 := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm _ (2*Real.pi*a^2)]
  refine (mean_disk x ha u m).trans ?_
  refine (setIntegral_mono_set ((hi.const_mul 4).add (hj.const_mul (a^2)))
    (ae_of_all _ (fun y => add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (dot_nonneg _ _)))) hs.eventuallyLE).trans ?_
  change (∫ y in q.inside, 4*(u.1 y-m)^2+a^2*dot u.1 u.1 y) ≤ _
  rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul,integral_const_mul]
  have he : energy 1 q.inside u = K * ∫ y in q.inside, dot u.1 u.1 y := by
    simp [energy,K,dot,pow_two]
  rw [he]
  generalize h1 : (∫ y in q.inside, (u.1 y-m)^2) = A
  generalize h2 : (∫ y in q.inside, dot u.1 u.1 y) = B
  have ha' : 0 ≤ A := h1 ▸ integral_nonneg fun y => sq_nonneg _
  have hb' : 0 ≤ B := h2 ▸ integral_nonneg fun y => dot_nonneg _ _
  field_simp
  linarith only [mul_nonneg (sq_nonneg a) ha',mul_nonneg (sq_nonneg K) hb']

end Debye.Radial

#print axioms Debye.Radial.mean_bound
