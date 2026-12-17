import DBCloudSparse
import DBCloudBalance
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ComplexConjugate Classical
noncomputable section
namespace Debye.Recovery.Cloud
variable {m M J k h T : ℕ} {U V : Plane} {α e : ℝ}
  {X : Type} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [BorelSpace X] {μ : Measure X} [IsGaussian μ] {F : Plane → StrongDual ℝ X}

/-! Combine the two mean-square bounds into a first-moment predictor.
Only Young's inequality is needed; in particular, independence between
small-scale responses and the displacement predictors is not assumed. -/

section
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {Q Z : Square h → Y → ℂ} {E : Square h → Y → ℝ} {g : Y → ℂ}
    {r C D B : ℝ}

lemma young_cost (hr : 0<r) (x y : ℝ) :
    2*x*|y| ≤ r*x^2+(1/r)*y^2 := by
  apply le_of_mul_le_mul_left _ hr
  have ha := sq_nonneg (r*x-|y|)
  rw [sub_sq,sq_abs] at ha
  field_simp
  nlinarith

omit [MeasurableSpace Y] in
lemma assemble_bound (hr : 0<r)
    (hn : ∀f, ‖g f‖=1)
    (he : ∀i f,‖Q i f-Z i f*g f‖ ≤ 2*‖Z i f‖*|E i f|) (f : Y) :
    ‖blend h Q f - g f‖ ≤
      av h (fun i=> r*‖Z i f‖^2+(1/r)*(E i f)^2) +
      (r+(1/r)*‖blend h Z f-1‖^2) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (blend h Z f*g f) _).trans
    (add_le_add ?_ ?_)
  · simp only [blend,sum_mul,smul_mul_assoc,←sum_sub_distrib, ←smul_sub]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _=>?_)
    rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (show 0≤uniformSquare h i by
      unfold uniformSquare;positivity)]
    exact mul_le_mul_of_nonneg_left ((he i f).trans (young_cost hr _ _)) (by
      unfold uniformSquare;positivity)
  · rw [show blend h Z f*g f-g f = (blend h Z f-1)*g f by ring,
        norm_mul,hn,mul_one]
    have hi := young_cost hr 1 ‖blend h Z f-1‖
    rw [abs_of_nonneg (norm_nonneg _)] at hi
    linarith [norm_nonneg (blend h Z f-1)]

lemma assemble (hh : 0<h) (hr : 0<r)
    (hn : ∀f, ‖g f‖=1) (hg : MemLp g 2 ν)
    (hQ : ∀i,MemLp (Q i) 2 ν) (hZ : ∀i,MemLp (Z i) 2 ν)
    (hE : ∀i,MemLp (E i) 2 ν)
    (he : ∀i f,‖Q i f-Z i f*g f‖ ≤ 2*‖Z i f‖*|E i f|)
    (hc : ∀i, (∫ f,‖Z i f‖^2 ∂ν) ≤ C)
    (hd : ∀i, (∫ f,(E i f)^2 ∂ν) ≤ D)
    (hb : (∫ f,‖blend h Z f-1‖^2 ∂ν) ≤ B) :
    (∫ f, ‖blend h Q f - g f‖ ∂ν) ≤ r*C+(1/r)*D+(r+(1/r)*B) := by
  let A (i : Square h) (f : Y) := r*‖Z i f‖^2+(1/r)*(E i f)^2
  have hx (i) : Integrable (fun f=>r*‖Z i f‖^2) ν :=
    (hZ i).norm.integrable_sq.const_mul r
  have hy (i) : Integrable (fun f=>(1/r)*(E i f)^2) ν :=
    (hE i).integrable_sq.const_mul _
  have hi (i) : Integrable (A i) ν := (hx i).add (hy i)
  have hi' : Integrable (fun f=>av h fun i=>A i f) ν :=
    integrable_finsetSum _ fun i _=>(hi i).const_mul _
  have hj : Integrable (fun f=>(1/r)*‖blend h Z f-1‖^2) ν :=
    ((blend_mem hZ).sub (memLp_const (1:ℂ))).norm.integrable_sq.const_mul _
  have hj' : Integrable (fun f=>r+(1/r)*‖blend h Z f-1‖^2) ν :=
    (integrable_const _).add hj
  refine le_trans (integral_mono
    (((blend_mem hQ).sub hg).integrable (by norm_num)).norm
    (hi'.add hj') (assemble_bound hr hn he)) ?_
  simp only [Pi.add_apply]
  rw [integral_add hi' hj',av_int hi,integral_add (integrable_const _) hj,integral_const_mul,
    integral_const,probReal_univ,one_smul]
  refine add_le_add (av_bound hh fun i=>?_) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hb (by positivity)))
  unfold A
  rw [integral_add (hx i) (hy i),integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc i) hr.le)
    (mul_le_mul_of_nonneg_left (hd i) (by positivity))

end
end Debye.Recovery.Cloud
