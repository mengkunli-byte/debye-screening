import DBCloudCorr
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ComplexConjugate Classical
noncomputable section
namespace Debye.Recovery.Cloud
variable {m M J k h T : ℕ} {U V : Plane} {α e : ℝ}
  {X : Type} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [BorelSpace X] {μ : Measure X} [IsGaussian μ] {F : Plane → StrongDual ℝ X}

/-! Covariance and first/second moments of the Wick-normalized phase
after subtracting a local sample mean. The shared angle is not observed. -/
def dip (F : Plane → StrongDual ℝ X) (k : ℕ) (U : Plane) (a : Square k) : StrongDual ℝ X :=
  ∑ i, uniformSquare k i • (F (place k U a) - F (place k U i))

omit [MeasurableSpace X] [BorelSpace X] in
lemma dip_mix (a : Square k) : ⇑(dip F k U a) = mix (uniformSquare k)
    (fun i => ⇑(F (place k U a) - F (place k U i))) := by
  funext f
  simp [dip,mix]

omit [MeasurableSpace X] [BorelSpace X] in
lemma dip_apply (hk : 0<k) (a : Square k) (f : X) :
    dip F k U a f = F (place k U a) f - shiftedMean F k U f := by
  rw [dip_mix]
  simp only [mix,sub_apply,mul_sub,sum_sub_distrib,←sum_mul,
    (uniform_weights hk).norm,one_mul,shiftedMean,place]
  simp only [uniformSquare,←mul_sum,div_eq_mul_inv]; ring

lemma dip_center (H : LogCloud μ F m α e) (hkm : k≤m) (hu : Aligned m J U) (a : Square k) :
    ∫ f, dip F k U a f ∂μ = 0 := by
  rw [dip_mix]
  simp only [mix]
  rw [integral_finsetSum _ (fun i _=>(IsGaussian.integrable_dual μ
    (F (place k U a)-F (place k U i))).const_mul _)]
  exact sum_eq_zero fun i _=>by
    rw [integral_const_mul,H.1 _ (site_cloud hkm hu i) _ (site_cloud hkm hu a),mul_zero]

lemma dip_cov (H : LogCloud μ F m α e) (hkm : k≤m) (hu : Aligned m J U) (hv : Aligned m J V)
    (a b : Square k) :
    cov[⇑(dip F k U a),⇑(dip F k V b);μ] = bracket α e k U V a b := by
  rw [covariance_eq_sub (IsGaussian.memLp_dual μ _ _ (by simp))
      (IsGaussian.memLp_dual μ _ _ (by simp)), dip_center H hkm hu,zero_mul,sub_zero]
  change dot μ ⇑(dip F k U a) ⇑(dip F k V b) = _
  rw [dip_mix,dip_mix,dot_mix_mix _ _ (fun i=>IsGaussian.memLp_dual μ _ _ (by simp))
    (fun i=>IsGaussian.memLp_dual μ _ _ (by simp))]
  unfold bracket av
  refine sum_congr rfl fun c _=>congrArg (uniformSquare k c * ·) ?_
  refine sum_congr rfl fun d _=>congrArg (uniformSquare k d * ·) ?_
  have h := H.2 _ (site_cloud hkm hu c) _ (site_cloud hkm hu a) _
    (site_cloud hkm hv d) _ (site_cloud hkm hv b)
  rw [covariance_eq_sub (IsGaussian.memLp_dual μ _ _ (by simp))
      (IsGaussian.memLp_dual μ _ _ (by simp)),
      H.1 _ (site_cloud hkm hu c) _ (site_cloud hkm hu a),zero_mul,sub_zero] at h
  exact h.trans (by ring)

def wick (μ : Measure X) (L : StrongDual ℝ X) (f : X) :=
  Real.exp (Var[⇑L;μ]/2) • atPhase (L f)

lemma wick_mem (μ : Measure X) [IsGaussian μ] (L : StrongDual ℝ X) : MemLp (wick μ L) 2 μ := by
  refine MemLp.of_bound (by unfold wick atPhase;fun_prop) (Real.exp (Var[⇑L;μ]/2)) ?_
  exact Filter.Eventually.of_forall fun f=> by
    rw [wick,norm_smul,phase_norm,mul_one,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

lemma wick_mean {L : StrongDual ℝ X} (hL : ∫ f,L f ∂μ = 0) :
    corr μ (wick μ L) (fun _=>1) = 1 := by
  rw [corr_int (wick_mem μ L) (memLp_const _)]
  simp only [wick,map_one,mul_one,Complex.smul_re,smul_eq_mul,atPhase,
    Complex.exp_ofReal_mul_I_re]
  rw [integral_const_mul,centred_cos hL,←Real.exp_add,show
    Var[⇑L;μ]/2+ -Var[⇑L;μ]/2=0 by ring,Real.exp_zero]

lemma wick_mixed {L M : StrongDual ℝ X} (hL : ∫ f,L f ∂μ = 0) (hM : ∫ f,M f ∂μ = 0) :
    corr μ (wick μ L) (wick μ M) = Real.exp (cov[⇑L,⇑M;μ]) := by
  rw [corr_int (wick_mem μ L) (wick_mem μ M)]
  have h (f : X) : (wick μ L f * conj (wick μ M f)).re =
      Real.exp (Var[⇑L;μ]/2)*Real.exp (Var[⇑M;μ]/2)*Real.cos (L f+(-1)*M f) := by
    simp only [wick,Complex.real_smul,map_mul,Complex.conj_ofReal]
    rw [mul_mul_mul_comm,←phase_sub,atPhase,←Complex.ofReal_mul,Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
    simp [sub_eq_add_neg]
  simp_rw [h]
  rw [integral_const_mul,centred_cos_sum hL hM,←Real.exp_add,←Real.exp_add]
  congr 1
  ring
end Debye.Recovery.Cloud
