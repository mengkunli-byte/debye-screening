import DBLogTrial

/-! Bilinear energy in polar coordinates, for smooth radial logarithms
paired against arbitrary compactly supported smooth tests. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Debye.Radial

def pt (x : Plane) (r θ : ℝ) : Plane :=
  (x.1+r*Real.cos θ,x.2+r*Real.sin θ)

def dir (θ : ℝ) : Plane := (Real.cos θ,Real.sin θ)

def dot (u v : Plane → ℝ) (y : Plane) : ℝ :=
  fderiv ℝ u y (1,0) * fderiv ℝ v y (1,0) +
  fderiv ℝ u y (0,1) * fderiv ℝ v y (0,1)

def pair (u v : Plane → ℝ) : ℝ := ∫ y, dot u v y

def ray (x : Plane) (v : Plane → ℝ) (r θ : ℝ) :=
  fderiv ℝ v (pt x r θ) (dir θ)

def mean (x : Plane) (r : ℝ) (v : Plane → ℝ) : ℝ :=
  Real.circleAverage (fun z : ℂ => v (z.re,z.im)) ⟨x.1,x.2⟩ r

variable {a b δ : ℝ}

lemma mean_eq (x : Plane) (r : ℝ) (v : Plane → ℝ) :
    2 * Real.pi * mean x r v = ∫ θ in -Real.pi..Real.pi, v (pt x r θ) := by
  have hn : 2 * Real.pi ≠ 0 := by positivity
  rw [mean, Real.circleAverage_eq_integral_add (-Real.pi),smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ hn,one_mul,
    intervalIntegral.integral_comp_add_right
      (fun θ => v ((circleMap ⟨x.1,x.2⟩ r θ).re,(circleMap ⟨x.1,x.2⟩ r θ).im)) (-Real.pi),
    zero_add,show 2 * Real.pi + -Real.pi = Real.pi by ring]
  simp [circleMap,pt,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

lemma ray_cont (x : Plane) (v : Test) :
    Continuous (fun p : Plane => ray x v.1 p.1 p.2) := by
  unfold ray
  exact ((v.2.1.continuous_fderiv (by simp)).comp
    (show Continuous (fun p : Plane => pt x p.1 p.2) by unfold pt; fun_prop)).clm_apply
      (by unfold dir; fun_prop)

lemma ray_at (x : Plane) (v : Test) (r θ : ℝ) :
    HasDerivAt (fun t => v.1 (pt x t θ)) (ray x v.1 r θ) r := by
  have hp : HasDerivAt (fun t => pt x t θ) (dir θ) r := by
    simpa [pt,dir] using
      (((hasDerivAt_id' r).mul_const (Real.cos θ)).const_add x.1).prodMk
        (((hasDerivAt_id' r).mul_const (Real.sin θ)).const_add x.2)
  exact (v.2.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hp

lemma dir_expand (v : Plane →L[ℝ] ℝ) (θ : ℝ) :
    v (dir θ) = Real.cos θ * v (1,0) + Real.sin θ * v (0,1) := by
  have he : dir θ = Real.cos θ • ((1,0) : Plane) + Real.sin θ • ((0,1) : Plane) := by
    ext <;> simp [dir]
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

lemma dot_polar (x : Plane) (v : Plane → ℝ) (ha : 0 < a)
    (hδ : 0 < δ) (b : ℝ) (p : Plane) (hp : 0 < p.1) :
    p.1 • dot (pot x a b δ) v (x + polarCoord.symm p) =
      -gate a b δ p.1 * ray x v p.1 p.2 := by
  have he : pt x p.1 p.2 = x + polarCoord.symm p := rfl
  rw [dot, pot_deriv ha hδ b (pol_ne x p hp),pot_deriv ha hδ b (pol_ne x p hp),
      sep_pol x p hp,ray,he,dir_expand]
  simp only [Prod.fst_add,Prod.snd_add,add_sub_cancel_left,polarCoord_symm_apply,
    slope,smul_eq_mul]
  field_simp
  ring

private lemma split_polar {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (F : Plane → ℝ) (hc : Continuous F) (hs : ∀ p : Plane, p.1 ∉ Ioc a b → F p = 0) :
    (∫ p in polarCoord.target, F p) =
      ∫ θ in -Real.pi..Real.pi, ∫ r in a..b, F (r,θ) := by
  let I := Ioo (-Real.pi) Real.pi
  have hi : IntegrableOn F (Ioc a b ×ˢ I) (volume.prod volume) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have he : (∫ p in polarCoord.target, F p) =
      ∫ p in Ioc a b ×ˢ I, F p ∂volume.prod volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    change (∫ p, F p ∂(volume.prod volume).restrict (Ioi (0:ℝ) ×ˢ I)) = _
    have hj : Ioc a b ×ˢ I ⊆ Ioi (0:ℝ) ×ˢ I := fun p hp => ⟨ha.trans hp.1.1,hp.2⟩
    have hz : ∀ p ∉ Ioc a b ×ˢ I, p ∈ Ioi (0:ℝ) ×ˢ I → F p = 0 :=
      fun p hp hp' => hs p (fun h => hp ⟨h,hp'.2⟩)
    rw [← Measure.restrict_restrict_of_subset hj]
    symm
    rw [← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    exact integral_congr_ae ((ae_restrict_mem
      (measurableSet_Ioi.prod measurableSet_Ioo)).mono fun p hp => by
        by_cases h : p ∈ Ioc a b ×ˢ I
        · exact indicator_of_mem h _
        · rw [indicator_of_notMem h,hz p h hp])
  rw [he, ← Measure.prod_restrict]
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi
  rw [integral_prod_symm _ hi, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  simp only [I, Measure.restrict_congr_set (Ioo_ae_eq_Ioc
    (μ:=volume) (a:=-Real.pi) (b:=Real.pi)),intervalIntegral.integral_of_le hab]

lemma pair_integral (x : Plane) (v : Test) (ha : 0 < a)
    (hab : a ≤ b) (hδ : 0 < δ) :
    pair (pot x a b δ) v.1 = ∫ θ in -Real.pi..Real.pi,
      ∫ r in a..b, -gate a b δ r * ray x v.1 r θ := by
  unfold pair
  rw [← integral_add_left_eq_self _ x, ← integral_comp_polarCoord_symm]
  let F := fun p : Plane => -gate a b δ p.1 * ray x v.1 p.1 p.2
  have he : Continuous F :=
    ((gate_smooth _ _ _).continuous.comp continuous_fst).neg.mul (ray_cont x v)
  refine Eq.trans ?_ (split_polar ha hab F he ?_)
  · apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    exact fun p hp => dot_polar x v.1 ha hδ b p hp.1
  · intro p hp
    by_cases h : p.1 ≤ a
    · simp [F,gate_left hδ h]
    · have hb : b ≤ p.1 := le_of_not_ge fun h' => hp ⟨lt_of_not_ge h,h'⟩
      simp [F,gate_right hδ hb]

end Debye.Radial
