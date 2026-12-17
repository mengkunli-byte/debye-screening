import DBRatioSignOrder
import DBActivityRisk
import DBRatioFold

/-! Independent dummy coordinates cost no off-diagonal covariance
and at most one per active dummy, even for the whole unscaled matrix. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox ProbabilityTheory

omit [DecidableEq ι] in
lemma normal_variance (h : B.Grounded) (ha : ∀ i,B.activity i = 0)
    (L : Module.Dual ℝ (ι → ℝ)) :
    (∫ x,L x ^ 2 ∂B.law) = B.dualVar L := by
  have := B.prob h
  have hm := L.continuous_of_finiteDimensional.measurable.aemeasurable (μ := B.law)
  have hh := Measure.ext_of_complexMGF_eq hm aemeasurable_id (B.gaussian_cmgf h ha L)
  rw [Measure.map_id] at hh
  have hw : (∫ x, x^2 ∂gaussianReal 0 (B.greenVar h L)) = B.dualVar L := by
    have he := variance_id_gaussianReal (μ:=0) (v:=B.greenVar h L)
    rw [variance_eq_integral aemeasurable_id] at he
    simp only [id_eq,integral_id_gaussianReal,sub_zero] at he
    exact he
  rw [←hh,integral_map hm (by fun_prop)] at hw
  exact hw

omit [DecidableEq ι] in
theorem real_variance (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i) (u : ι → ℝ) {V : ℝ}
    (hd : ∀ x,2*fieldSum u x-B.q x ≤ V) :
    (∫ x,fieldSum u x ^ 2 ∂B.law) ≤ V := by
  apply (B.lower_activity (D:=B.bare) rfl h h le_rfl ha u).trans
  have he : fieldSum u = source u := by funext x;rw [source_apply];rfl
  rw [he,normal_variance (B:=B.bare) h (fun _ => rfl)]
  apply (B.bare.dualVar_isLUB h _).2
  rintro _ ⟨x,rfl⟩
  rw [source_apply]
  exact hd x

lemma dummy_site (h : Admits B Hᶜ) (ha : ∀ i,0 ≤ B.activity i)
    {i : ι} (hi : i ∈ H) : fieldCov (ground B H).law i i ≤ 1/2 := by
  let u : ι → ℝ := fun j => if i = j then 1 else 0
  have hu (x : ι → ℝ) : fieldSum u x = x i := by simp [fieldSum,u,ite_mul]
  have he := real_variance (ground_grounded B H h) (ground_positive _ _ ha) u (V:=1/2) (by
    intro x
    have hb := single_le_sum (f:=fun j => x j ^ 2) (fun j _ => sq_nonneg _) hi
    rw [hu,q_ground]
    nlinarith only [hb,h.q0 (wipe H x),sq_nonneg (2*x i-1)])
  rw [fieldCov_eq]
  simpa only [hu,sq] using he

omit [Fintype ι] in
lemma ground_spin {i : ι} (hi : i ∈ H) (x : ι → ℝ) :
    wipe H (Spin.spin (fun j => decide (i=j)) x) = wipe H x := by
  ext j
  by_cases hj : i=j
  · subst j; simp [wipe,hi]
  simp [wipe,Spin.spin,Spin.val,hj]

lemma dummy_off (B : RealBox ι) {i j : ι} (hi : i ∈ H) (hj : i ≠ j) :
    fieldCov (ground B H).law i j = 0 := by
  let s : Spin.Signs ι := fun k => decide (i=k)
  have hw (x : ι → ℝ) : (ground B H).weight (Spin.reflect s x) = (ground B H).weight x := by
    rw [Spin.reflect_eq,weight_ground,weight_ground,ground_spin hi]
    have hb (k : ι) : Spin.spin s x k ^ 2 = x k ^ 2 := by
      simp [Spin.spin,mul_pow]
    simp only [hb]
  have hh := (Spin.reflect_pres s).integral_comp'
    (fun x => (ground B H).weight x * (x i * x j))
  have h₁ (x : ι → ℝ) : Spin.reflect s x i = -x i := by
    simp [Spin.reflect_eq,s,Spin.spin,Spin.val]
  have h₂ (x : ι → ℝ) : Spin.reflect s x j = x j := by
    simp [Spin.reflect_eq,s,Spin.spin,Spin.val,hj]
  simp only [hw,h₁,h₂,neg_mul,mul_neg,integral_neg] at hh
  rw [fieldCov_eq,RealBox.eval]
  rw [show (∫ x,(ground B H).weight x * (x i * x j)) = 0 by linarith only [hh],zero_div]

end Debye.Pins
