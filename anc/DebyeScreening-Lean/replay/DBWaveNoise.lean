import DBWavePredict
open MeasureTheory Finset ProbabilityTheory
open scoped ProbabilityTheory Classical
noncomputable section
namespace Debye.Grid
open Sensor
variable {d d₀ D σ C : ℝ} {n : ℕ}

lemma noise_shift (D : ℝ) (s : Heights n) :
    (gaussPi D (0:Heights n)).map (fun x=>s+x) = gaussPi D s := by
  have hm (i : Site n) : IsProbabilityMeasure
      ((gaussianReal 0 (noiseVar D)).map (fun x=>s i+x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  unfold gaussPi
  change (Measure.pi (fun _ : Site n=> gaussianReal 0 (noiseVar D))).map
    (fun x i=>s i+x i) = _
  rw [Measure.pi_map_pi (f:=fun i x=>s i+x) (fun _=>by fun_prop)]
  simp only [gaussianReal_map_const_add,zero_add]

lemma char_noise (d : NNReal) (t:ℝ) :
    ∫ x, phase (t*x) ∂gaussianReal 0 d =
      (Real.exp (-(d:ℝ)*(t*t)/2):ℂ) := by
  have h (x:ℝ) : phase (t*x)=Complex.exp (↑(inner ℝ x t)*Complex.I) := by
    simp [phase,mul_comm]
  simp_rw [h]
  rw [←charFun_apply,charFun_gaussianReal,Complex.ofReal_exp]
  push_cast
  ring_nf

lemma noise_centred (D : ℝ) :
    Order.Centred (gaussPi D (0:Heights n)) (isotropic (noiseVar D)) := by
  intro f
  conv_lhs => enter [2,x]; rw [Order.f_basis f x,Sensor.phase_sum]
  unfold gaussPi
  rw [integral_fintype_prod_eq_prod (fun i x=>phase (f ((Pi.basisFun ℝ _) i)*x))]
  simp only [Pi.zero_apply,char_noise]
  rw [← Complex.ofReal_prod,←Real.exp_sum]
  rw [iso_pair,← Finset.sum_div, mul_sum, ← Finset.sum_neg_distrib]
  simp only [neg_mul]

lemma noise_psd (D : ℝ) (f:Observable (Site n)) :
    0≤f (isotropic (noiseVar D) f) := by
  rw [iso_pair]
  exact mul_nonneg (NNReal.coe_nonneg _) (sum_nonneg fun _ _=>mul_self_nonneg _)

lemma noise_second (D : ℝ) (v : Heights n) :
    (∫⁻ x, ENNReal.ofReal ((fieldSum v x)^2) ∂gaussPi D 0) =
      ENNReal.ofReal ((noiseVar D:ℝ)*∑i,(v i)^2) := by
  let μ := gaussPi D (0:Heights n)
  let L : StrongDual ℝ (Heights n) := LinearMap.toContinuousLinearMap (RealBox.source v)
  have h : Order.Centred μ (isotropic (noiseVar D)) := noise_centred D
  have := h.gauss (noise_psd D)
  have hi := (IsGaussian.memLp_dual μ L 2 (by simp)).integrable_sq
  have hv := h.var (noise_psd D) L
  rw [variance_eq_integral L.continuous.aemeasurable,h.mean (noise_psd D)] at hv
  simp only [sub_zero] at hv
  have ht (i : Site n) : L ((Pi.basisFun ℝ (Site n)) i) = v i := by
    change RealBox.source v _ = _
    simp [RealBox.source_apply,Pi.basisFun_apply,Pi.single_apply]
  have hl (x:Heights n) : fieldSum v x = L x :=
    (RealBox.source_apply v x).symm
  simp_rw [hl]
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>sq_nonneg _), hv]
  change ENNReal.ofReal (L.toLinearMap (isotropic (noiseVar D) L.toLinearMap)) = _
  rw [iso_pair]
  simp only [ContinuousLinearMap.coe_coe,ht,pow_two]

lemma wave_add (b : Site n) (hd : 0<d) (hd₀ : d<d₀) (D : ℝ) :
    ((Order.geom (largeCov b (hd.trans hd₀) (loosen d d₀))).prod
      (gaussPi D (0:Heights n))).map (fun p=>p.1+p.2) =
      waveGaussian b (hd.trans hd₀) ((stiffness (loosen d d₀))⁻¹+noiseVar D) := by
  have hl := (loosen_ok hd hd₀).1
  have hs : 0≤(stiffness (loosen d d₀))⁻¹+(noiseVar D:ℝ) := by unfold stiffness; positivity
  have := Order.geom_prob (largeCov b (hd.trans hd₀) (loosen d d₀))
  have : IsProbabilityMeasure (waveGaussian b (hd.trans hd₀) _) := Order.geom_prob
    (waveCov b (hd.trans hd₀) ((stiffness (loosen d d₀))⁻¹+noiseVar D))
  apply Measure.ext_of_charFunDual
  rw [charFunDual_map_add_prod_eq_mul]
  funext f
  rw [Pi.mul_apply,Order.cf (large_law b _ hl),Order.cf (noise_centred D),
    Order.cf (wave_signal b _ hs),← Complex.ofReal_mul,←Real.exp_add]
  have he (x : Heights n) : f x = f.toLinearMap x := rfl
  simp only [he,waveCov,largeCov,LinearMap.add_apply,map_add,iso_pair]
  ring_nf
end Debye.Grid
