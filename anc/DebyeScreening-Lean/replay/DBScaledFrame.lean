import DBDilateLimit
import DBBulkLaw

/-! Local σ-fields and real motion invariance under a dilation. -/
open MeasureTheory Filter
noncomputable section
namespace Debye.Dilation
variable (r : ℝ) (hr : 0 < r) (d : ℝ) {μ : Law} {c : ℝ}

include hr in
lemma dist_mul (x y : Plane) : sep (r • x) (r • y) = r * sep x y := by
  simp only [sep,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,←mul_sub,mul_pow,←mul_add]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]

lemma closed' (q : Square) (x : Plane) :
    x ∈ (box r hr q).closed ↔ r⁻¹ • x ∈ q.closed := by
  simpa [hr.ne'] using closed r hr q (r⁻¹ • x)

lemma separated {Q R : Square} {D : ℝ} (h : Separated Q R D) :
    Separated (box r hr Q) (box r hr R) (r * D) := by
  intro x hx y hy
  have hs := mul_le_mul_of_nonneg_left
    (h _ ((closed' r hr Q x).mp hx) _ ((closed' r hr R y).mp hy)) hr.le
  rw [←dist_mul r hr,smul_inv_smul₀ hr.ne',smul_inv_smul₀ hr.ne'] at hs
  exact hs

lemma unscaled_local {q : Square} {w : Weight} (hw : w.localTo q) :
    (unscaled r hr w).localTo (box r hr q) :=
  fun x hx => hw _ (mt (closed' r hr q x).mpr hx)

lemma test_local {q : Square} {f : Test} (hf : f.localTo q) :
    (test r hr f).localTo (box r hr q) := by
  intro x hx
  change _ * f.1 (r⁻¹ • x) = 0
  rw [hf _ (mt (closed' r hr q x).mpr hx),mul_zero]

lemma localized (q : Square) :
    @Measurable Sample Sample (obsSpace (boxLocal (box r hr q))) (obsSpace (boxLocal q))
      (map r hr d) := by
  apply measurable_iff_comap_le.mpr
  unfold obsSpace
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro i
  rw [MeasurableSpace.comap_comp]
  exact (box_obs_eval (box r hr q) ⟨test r hr i.1,test_local r hr i.2⟩).comap_le

theorem windows (h : FixedWindows μ c) :
    FixedWindows (μ.map (map r hr d)) (c*r) := by
  intro ρ hρ
  obtain ⟨K,hK,h⟩ := h (r*ρ) (by positivity)
  refine ⟨K,hK,?_⟩
  intro Q R D hQ hR hD F G A B hA hB hF hG hF' hG'
  have hf := Measurable.mono hF (box_obs_le Q) le_rfl
  have hg := Measurable.mono hG (box_obs_le R) le_rfl
  have hu := (measurable_map r hr d).aemeasurable (μ:=μ)
  have hh := h (box r hr Q) (box r hr R) (r*D) (congrArg (r*·) hQ) (congrArg (r*·) hR)
    (separated r hr hD) (F ∘ map r hr d) (G ∘ map r hr d) A B hA hB
    (hF.comp (localized r hr d Q)) (hG.comp (localized r hr d R))
    (fun _ => hF' _) (fun _ => hG' _)
  unfold covar
  rw [integral_map hu (show Measurable (fun a => F a * G a) from hf.mul hg).aestronglyMeasurable,
    integral_map hu hf.aestronglyMeasurable,integral_map hu hg.aestronglyMeasurable,
    show -(c*r)*D = -c * (r*D) by ring]
  exact hh

theorem euclidean (h : EuclideanLaw μ) : EuclideanLaw (μ.map (map r hr d)) := by
  intro T hT ht I hI f g hfg
  let U : Plane → Plane := fun x => r • T (r⁻¹ • x)
  have hU : Function.Surjective U := by
    intro y
    obtain ⟨x,hx⟩ := hT (r⁻¹ • y)
    exact ⟨r • x,by unfold U;rw [inv_smul_smul₀ hr.ne',hx,smul_inv_smul₀ hr.ne']⟩
  have hu (x y : Plane) : sep (U x) (U y) = sep x y := by
    unfold U;rw [dist_mul r hr,ht,←dist_mul r hr,smul_inv_smul₀ hr.ne',smul_inv_smul₀ hr.ne']
  have he (i : I) (x : Plane) : (test r hr (f i)).1 (U x) = (test r hr (g i)).1 x := by
    simp only [test, Test.scale,pull,U,inv_smul_smul₀ hr.ne',hfg]
  rw [Measure.map_map (show Measurable (fun a : Sample => fun i => a.1 (f i)) from measurable_pi_iff.mpr (fun i => measurable_eval (f i)))
    (measurable_map r hr d),Measure.map_map (show Measurable (fun a : Sample => fun i => a.1 (g i)) from measurable_pi_iff.mpr (fun i => measurable_eval (g i)))
    (measurable_map r hr d)]
  exact h U hU hu I hI (test r hr ∘ f) (test r hr ∘ g) he

end Debye.Dilation
