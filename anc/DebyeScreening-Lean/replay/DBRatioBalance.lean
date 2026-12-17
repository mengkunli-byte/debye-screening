import DBRatioDummy

/-! An auxiliary diagonal mass allows a single susceptibility matrix for
all refinements of a fixed history. This never changes a live-coordinate
marginal. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox
variable (B : RealBox ι) (H : Finset ι) (R : RealBox ι)

omit [DecidableEq ι] in
lemma var_pos (h : B.Grounded) (i : ι) : 0 < fieldCov B.law i i := by
  rw [B.fieldCov_eq,B.eval]
  apply div_pos _ (B.Z_pos h)
  simp only [←sq]
  apply (integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (B.weight_pos _).le (sq_nonneg _)) (B.second_int h i)).mpr
  let f := fun x : ι → ℝ => B.weight x * (x i)^2
  have hf : Continuous f := B.weight_cont.mul ((continuous_apply i).pow 2)
  exact hf.isOpen_support.measure_pos volume ⟨(fun _ => 1), by
    change B.weight (fun _ => 1) * 1 ^2 ≠ 0
    simpa using (B.weight_pos (fun _ => 1)).ne'⟩

def boost : RealBox ι := {(ground B H) with
  mass := fun i => (ground B H).mass i +
    if i ∈ H then (fieldCov R.law i i)⁻¹ else 0}

lemma boost_ok (h : Admits B Hᶜ) (hr : R.Grounded) : (boost B H R).Grounded := by
  have hg := ground_grounded B H h
  have hm (i : ι) : (ground B H).mass i ≤ (boost B H R).mass i := by
    simp only [boost,le_add_iff_nonneg_right]
    split <;> first | exact (inv_pos.mpr (var_pos R hr i)).le | exact le_rfl
  refine ⟨hg.1,fun i => (hg.2.1 i).trans (hm i),?_⟩
  intro S hs he
  obtain ⟨i,hin,hi⟩ := hg.2.2 S hs he
  exact ⟨i,hin,hi.trans_le (hm i)⟩

lemma q_boost (x : ι → ℝ) :
    (boost B H R).q x = (ground B H).q x +
       ∑ i∈H, (fieldCov R.law i i)⁻¹ * x i ^ 2 := by
  simp only [boost,q,add_mul,ite_mul,zero_mul,sum_add_distrib]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,add_right_comm]

lemma weight_boost (x : ι → ℝ) :
    (boost B H R).weight x =
      Real.exp (-(∑ i∈H,(fieldCov R.law i i)⁻¹ * x i ^ 2)/2) * (ground B H).weight x := by
  rw [weight,weight,q_boost,← Real.exp_add]
  congr 1
  rw [show (boost B H R).phaseSum x = (ground B H).phaseSum x from rfl]
  ring

variable {B H R}
lemma boost_site (h : Admits B Hᶜ) (ha : ∀ i,0 ≤ B.activity i)
    (hr : R.Grounded) {i : ι} (hi : i ∈ H) :
    fieldCov (boost B H R).law i i ≤ fieldCov R.law i i := by
  let u : ι → ℝ := fun j => if i = j then 1 else 0
  have hu (x : ι → ℝ) : fieldSum u x = x i := by simp [fieldSum,u,ite_mul]
  have he := real_variance (boost_ok B H R h hr) (ground_positive B H ha) u
      (V:=fieldCov R.law i i) (by
    intro x
    have h' := var_pos R hr i
    have hb := single_le_sum (f:=fun j => (fieldCov R.law j j)⁻¹*x j ^ 2)
      (fun j _ => mul_nonneg (inv_pos.mpr (var_pos R hr j)).le (sq_nonneg _)) hi
    have hm : 2*x i - (fieldCov R.law i i)⁻¹ * x i^2 ≤ fieldCov R.law i i := by
      field_simp
      nlinarith only [sq_nonneg (x i - fieldCov R.law i i)]
    rw [hu,q_boost]
    linarith only [hb,(ground B H).q_nonnegative (ground_grounded B H h) x,hm])
  rw [fieldCov_eq]
  simpa only [hu,sq] using he

lemma boost_off (B R : RealBox ι) {i j : ι} (hi : i ∈ H) (hj : i ≠ j) :
    fieldCov (boost B H R).law i j = 0 := by
  let s : Spin.Signs ι := fun k => decide (i=k)
  have hw (x : ι → ℝ) : (boost B H R).weight (Spin.reflect s x) = (boost B H R).weight x := by
    rw [Spin.reflect_eq,weight_boost,weight_boost,weight_ground,weight_ground,ground_spin hi]
    simp only [Spin.spin,mul_pow,Spin.val_sq,one_mul]
  have hh := (Spin.reflect_pres s).integral_comp'
    (fun x => (boost B H R).weight x * (x i * x j))
  have h₁ (x : ι → ℝ) : Spin.reflect s x i = -x i := by
    simp [Spin.reflect_eq,s,Spin.spin,Spin.val]
  have h₂ (x : ι → ℝ) : Spin.reflect s x j = x j := by
    simp [Spin.reflect_eq,s,Spin.spin,Spin.val,hj]
  simp only [hw,h₁,h₂,neg_mul,mul_neg,integral_neg] at hh
  rw [fieldCov_eq,RealBox.eval]
  rw [show (∫ x,(boost B H R).weight x * (x i * x j)) = 0 by linarith only [hh],zero_div]

end Debye.Pins
