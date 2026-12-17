import DBGradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! One-dimensional bound used on the coordinate segments of a square. -/
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace Debye.Energy

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

lemma l2_pair {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hg.toLp g, hf.toLp f⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

lemma cs {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, (f x)^2 ∂μ) * ∫ x, (g x)^2 ∂μ := by
  simp_rw [sq (f _),sq (g _)]
  rw [← l2_pair hf hg, ← l2_pair hf hf, ← l2_pair hg hg,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,mul_comm,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) _

lemma cs_one [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ)^2 ≤ μ.real univ * ∫ x, (f x)^2 ∂μ := by
  simpa using cs (memLp_const (μ:=μ) (p:=2) (1:ℝ)) hf

lemma one_axis {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    {l r a b : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) :
    (f b - f a)^2 ≤ (r-l) * ∫ t in Ioo l r,(g t)^2 := by
  have hlr := ha.1.trans ha.2
  have h : uIoc a b ⊆ Icc l r := by
    intro t ht
    exact ⟨le_trans (le_min ha.1 hb.1) ht.1.le, le_trans ht.2 (max_le ha.2 hb.2)⟩
  have hm : MemLp (fun t => ‖g t‖) 2 (volume.restrict (Icc l r)) :=
    (memLp_two_iff_integrable_sq hg.norm.aestronglyMeasurable).mpr (hg.norm.pow 2).integrableOn_Icc
  have hs : ‖f b - f a‖ ≤ ∫ t in Icc l r,‖g t‖ := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (hg.intervalIntegrable a b)]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_mono_set (hg.norm.integrableOn_Icc)
        (ae_of_all _ fun x => norm_nonneg (g x)) h.eventuallyLE)
  have h' := (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans (cs_one hm)
  simp only [Real.norm_eq_abs,sq_abs,Measure.real,Measure.restrict_apply_univ,
    Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)] at h'
  rwa [← integral_Icc_eq_integral_Ioo]

lemma along₁ (u : Test) (y : ℝ) {l r a b : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) :
    (u.1 (b,y) - u.1 (a,y))^2 ≤ (r-l) * ∫ t in Ioo l r,((u.dir Test.e₁).1 (t,y))^2 :=
  one_axis (f:=fun t => u.1 (t,y)) (g:=fun t => (u.dir Test.e₁).1 (t,y))
    (fun t => (u.diff (t,y)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y)))
    ((u.dir Test.e₁).2.1.continuous.comp (by fun_prop)) ha hb

lemma along₂ (u : Test) (x : ℝ) {l r a b : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) :
    (u.1 (x,b) - u.1 (x,a))^2 ≤ (r-l) * ∫ t in Ioo l r,((u.dir Test.e₂).1 (x,t))^2 :=
  one_axis (f:=fun t => u.1 (x,t)) (g:=fun t => (u.dir Test.e₂).1 (x,t))
    (fun t => (u.diff (x,t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t)))
    ((u.dir Test.e₂).2.1.continuous.comp (by fun_prop)) ha hb

end Debye.Energy
