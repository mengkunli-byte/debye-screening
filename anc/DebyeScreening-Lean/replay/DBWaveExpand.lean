import DBWaveNoise
open MeasureTheory Finset ProbabilityTheory
open scoped ProbabilityTheory Classical
noncomputable section
namespace Debye.Grid
open Sensor
variable {d d₀ D σ C : ℝ} {n : ℕ}

lemma waveGaussian_expand (b : Site n) (hd : 0<d) (hd₀ : d<d₀) (D : ℝ) :
    ((oracleLaw b d (hd.trans hd₀)).prod (gaussPi D (0:Heights n))).map
       (fun p=>p.1+p.2) =
    expand (waveGaussian b (hd.trans hd₀) ((stiffness (loosen d d₀))⁻¹+noiseVar D)) := by
  let ξ := Order.geom (largeCov b (hd.trans hd₀) (loosen d d₀))
  let ν := gaussPi D (0:Heights n)
  have : IsProbabilityMeasure ξ := Order.geom_prob _
  unfold oracleLaw expand
  rw [←wave_add b hd hd₀ D]
  have hh := flip_push ξ ν angleLaw (fun z i=>z.1 i+z.2) id
    (fun z=>z.1+z.2) (fun z=>z.1+z.2) (fun z i=>z.1 i+z.2)
    (by fun_prop) measurable_id (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x y t=>by ext; simp;ring)
  rw [Measure.map_id] at hh
  exact hh

def penalty {n:ℕ} (v:Heights n) (F:(Site n→ℂ)→ℝ) (y:Heights n) :=
  ENNReal.ofReal (chargeLoss (∑ i,v i) (fieldSum v y-F (wrap y)))

lemma penalty_meas (v:Heights n) {F:(Site n→ℂ)→ℝ} (hF:Measurable F) :
    Measurable (penalty v F) := by
  have hc := (loss_ok (∑ i,v i)).2
  exact (hc.measurable.comp (Measurable.sub (by unfold fieldSum;fun_prop)
    (hF.comp wrap_cont.measurable))).ennreal_ofReal

lemma penalty_bound (b : Site n) (hd : 0<d) (hd₀ : d<d₀) (D : ℝ) (v : Heights n)
    {F:(Site n→ℂ)→ℝ} (hF:Measurable F) :
    err b d (hd.trans hd₀) D v (chargeLoss (∑ i,v i)) F ≤
      2 * (∫⁻ x, penalty v F x ∂expand (waveGaussian b (hd.trans hd₀)
          ((stiffness (loosen d d₀))⁻¹+noiseVar D))) +
      2 * ENNReal.ofReal ((noiseVar D:ℝ)*∑ i, (v i)^2) := by
  let P := oracleLaw b d (hd.trans hd₀)
  let ν := gaussPi D (0:Heights n)
  let q := ∑ i,v i
  have hf (s:Heights n) : Measurable (fun y => ENNReal.ofReal
       (chargeLoss q (fieldSum v s-F (wrap y)))) :=
    ((loss_ok q).2.measurable.comp
      (measurable_const.sub (hF.comp wrap_cont.measurable))).ennreal_ofReal
  have hp := penalty_meas v hF
  have hpp : Measurable (fun u:Heights n×Heights n=>penalty v F (u.1+u.2)) :=
    hp.comp (measurable_fst.add measurable_snd)
  have hn : Measurable (fun u:Heights n×Heights n=>
      ENNReal.ofReal ((fieldSum v u.2)^2)) := by unfold fieldSum;fun_prop
  rw [← waveGaussian_expand b hd hd₀ D,lintegral_map hp (show Measurable (fun z: Heights n×Heights n=>z.1+z.2) by fun_prop),
      ←noise_second D v]
  have he : (∫⁻ u:Heights n×Heights n, ENNReal.ofReal ((fieldSum v u.2)^2) ∂P.prod ν) =
      ∫⁻ x, ENNReal.ofReal ((fieldSum v x)^2) ∂ν := by
    rw [lintegral_prod _ hn.aemeasurable]
    simp [P]
  rw [←he,←lintegral_const_mul _ hpp,←lintegral_const_mul _ hn,
    ←lintegral_add_left (hpp.const_mul _)]
  rw [lintegral_prod (fun z : Heights n × Heights n =>
         2 * penalty v F (z.1+z.2) + 2 * ENNReal.ofReal (fieldSum v z.2 ^ 2))
      ((hpp.const_mul 2).add (hn.const_mul 2)).aemeasurable]
  refine lintegral_mono fun s=>?_
  rw [←noise_shift D s,lintegral_map (hf s) (show Measurable (fun y:Heights n=>s+y) by fun_prop)]
  refine lintegral_mono fun y=>?_
  let t := fieldSum v (s+y)-F (wrap (s+y))
  have hu : fieldSum v s-F (wrap (s+y)) = t + -fieldSum v y := by
    simp only [t,fieldSum,Pi.add_apply,mul_add,sum_add_distrib]
    ring
  change ENNReal.ofReal (chargeLoss q (fieldSum v s - F (wrap (s+y)))) ≤
    2*ENNReal.ofReal (chargeLoss q t)+2*ENNReal.ofReal ((fieldSum v y)^2)
  rw [hu]
  refine (ENNReal.ofReal_le_ofReal (loss_shift q t (-fieldSum v y))).trans_eq ?_
  rw [neg_sq,ENNReal.ofReal_add (mul_nonneg (by norm_num) (loss_nonneg ..))
      (by positivity),ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  norm_num

end Debye.Grid
