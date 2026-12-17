import DBGaussianOrder
import DBNeumannRisk
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
open MeasureTheory Finset
noncomputable section
namespace Debye.Order
variable {ι J : Type} [Fintype ι] [Fintype J]

lemma lifted_nonneg {B : RealBox ι} {D : RealBox J} (hb : B.Grounded) (hd : D.Grounded)
    (T : (ι → ℝ) →ₗ[ℝ] (J → ℝ)) (lift : ∀ x, D.q (T x) ≤ B.q x)
    (f : (J → ℝ) → ℝ) (hf : Continuous f)
    (h : ∀ z, 0 ≤ ∫ x, f (T x + z) ∂B.bare.law) :
    0 ≤ ∫ y, f y ∂D.bare.law := by
  have := B.bare.prob hb
  obtain ⟨ξ,hξ,hc⟩ := compare_lift hb hd T (LinearMap.id)
    (fun x => ⟨_,rfl,lift x⟩)
  rw [LinearMap.id_coe,Measure.map_id] at hc
  rw [← hc, integral_map (by fun_prop) hf.aestronglyMeasurable]
  have hm := T.continuous_of_finiteDimensional.measurable
  have := (Measure.isProbabilityMeasure_map_iff
    hm.aemeasurable (μ:=B.bare.law)).2 inferInstance
  by_cases hi : Integrable (fun x : (J → ℝ) × (J → ℝ) => f (x.1+x.2))
      ((B.bare.law.map T).prod ξ)
  · rw [integral_prod_symm _ hi]
    apply integral_nonneg
    intro y
    change 0 ≤ ∫ x, f (x+y) ∂B.bare.law.map T
    rw [integral_map hm.aemeasurable (by fun_prop)]
    exact h y
  · rw [integral_undef hi]

def ext (e : ι ↪ J) : (ι → ℝ) →ₗ[ℝ] (J → ℝ) :=
  ∑ i, (LinearMap.proj (R:=ℝ) (φ:=fun _ : ι => ℝ) i).smulRight ((Pi.basisFun ℝ J) (e i))

lemma ext_in (e : ι ↪ J) (x : ι → ℝ) (i : ι) : ext e x (e i) = x i := by
  classical
  simp [ext, LinearMap.sum_apply, Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]

lemma ext_out (e : ι ↪ J) (x : ι → ℝ) (j : J) (hj : j ∉ Set.range e) :
    ext e x j = 0 := by
  classical
  simp only [ext, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smulRight_apply,Pi.smul_apply]
  refine sum_eq_zero fun i _ => ?_
  have hn : e i ≠ j := fun he => hj ⟨i,he⟩
  simp [Pi.basisFun_apply,hn.symm]

open Classical
lemma split (e : ι ↪ J) (f : J → ℝ) :
    (∑ j, f j) = (∑ i, f (e i)) + ∑ j ∈ univ.filter (· ∉ Set.range e), f j := by
  classical
  rw [← sum_map, show univ.map e = univ.filter (· ∈ Set.range e) by
    ext j; simp]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

lemma ext_sum (e : ι ↪ J) (x : ι → ℝ) (u : J → ℝ) :
    (∑ j, ext e x j * u j) = ∑ i, x i * u (e i) := by
  rw [split e]
  simp only [ext_in]
  exact add_eq_left.mpr (sum_eq_zero fun j hj => by
    rw [ext_out e x j (mem_filter.mp hj).2, zero_mul])

lemma ext_sq (e : ι ↪ J) (x : ι → ℝ) :
    (∑ j, (ext e x j)^2) = ∑ i, (x i)^2 := by
  simp only [sq,ext_sum,ext_in]

lemma ext_total (e : ι ↪ J) (x : ι → ℝ) :
    (∑ j, ext e x j) = ∑ i, x i := by
  simpa using ext_sum e x (fun _ => 1)

open RealBox
lemma ext_phase (e : ι ↪ J) (x : ι → ℝ) (D : RealBox J) (w : J → ℝ) :
    D.phaseSum (ext e x + w) = (∑ i, D.activity (e i) * Real.cos (x i + w (e i))) +
      D.phaseSum w - (∑ i, D.activity (e i) * Real.cos (w (e i))) := by
  classical
  rw [phaseSum,phaseSum,split e,split e (fun j => D.activity j * Real.cos (w j))]
  simp only [Pi.add_apply,ext_in]
  have he : (∑ j ∈ univ.filter (· ∉ Set.range e),
    D.activity j * Real.cos (ext e x j + w j)) =
      ∑ j ∈ univ.filter (· ∉ Set.range e), D.activity j * Real.cos (w j) :=
    sum_congr rfl fun j hj => by rw [ext_out e x j (mem_filter.mp hj).2,zero_add]
  rw [he]
  ring


lemma shifted_risk (B : RealBox ι) (h : B.Grounded) (a θ : ι → ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ B.activity) (u : ι → ℝ) (m : ℝ) :
    0 ≤ ∫ x, sensor a θ x * ((fieldSum u x - m)^2 -
      (∫ y, (fieldSum u y)^2 ∂B.law)) ∂B.bare.law := by
  let C := ∫ y, (fieldSum u y)^2 ∂B.law
  have := B.bare.prob h
  have hc : Integrable (sensor a θ) B.bare.law := by
    refine (integrable_const (Real.exp (∑ i, |a i|))).mono' (show Continuous (sensor a θ) by unfold sensor; fun_prop).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,sensor,abs_of_pos (Real.exp_pos _)]
    exact sensor_upper a θ x
  have ht := hc.mul_const C
  have hdiff : ∀ g v : (ι → ℝ) → ℝ, Integrable v B.bare.law →
      (∫ x, v x ∂B.bare.law) ≤ (∫ x, g x ∂B.bare.law) →
      0 ≤ ∫ x, g x - v x ∂B.bare.law := by
    intro g v hv hgv
    by_cases hi : Integrable (fun x => g x - v x) B.bare.law
    · have hk : Integrable g B.bare.law :=
        (hi.add hv).congr (Filter.Eventually.of_forall fun x => sub_add_cancel (g x) (v x))
      rw [integral_sub hk hv,sub_nonneg]
      exact hgv
    · rw [integral_undef hi]
  simp_rw [mul_sub]
  apply hdiff _ _ ht
  rw [integral_mul_const]
  exact B.bare_risk a θ h ha ha' u m

lemma input_risk (B : RealBox ι) (D : RealBox J) (h : B.Grounded) (e : ι ↪ J)
    (ha : 0 ≤ D.activity) (hab : D.activity ∘ e ≤ B.activity)
    (u : J → ℝ) (w : J → ℝ) :
    0 ≤ ∫ x, Real.exp (D.phaseSum (ext e x + w)) *
      ((fieldSum u (ext e x + w))^2 -
      (∫ y, (fieldSum (u ∘ e) y)^2 ∂B.law)) ∂B.bare.law := by
  have he (x : ι → ℝ) :
      Real.exp (D.phaseSum (ext e x+w)) =
        Real.exp (D.phaseSum w - (∑ i, D.activity (e i)*Real.cos (w (e i)))) *
        sensor (D.activity ∘ e) (w ∘ e) x := by
    rw [ext_phase,sensor,← Real.exp_add]
    simp only [Function.comp_apply]
    congr 1
    ring
  have hs (x : ι → ℝ) : fieldSum u (ext e x + w) = fieldSum (u ∘ e) x - -fieldSum u w := by
    simp only [fieldSum,Pi.add_apply,mul_add,sum_add_distrib,Function.comp_apply,sub_neg_eq_add]
    simpa only [mul_comm,add_left_inj] using congrArg (· + ∑ j, u j * w j) (ext_sum e x u)
  simp_rw [he,hs,mul_assoc]
  rw [integral_const_mul]
  exact mul_nonneg (Real.exp_pos _).le
    (shifted_risk B h _ _ (fun i => ha (e i)) hab _ _)


end Debye.Order

