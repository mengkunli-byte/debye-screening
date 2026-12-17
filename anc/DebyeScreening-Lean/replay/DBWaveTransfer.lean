import DBWaveExpand
open MeasureTheory Finset ProbabilityTheory
open scoped ProbabilityTheory Classical
noncomputable section
namespace Debye.Grid
open Sensor
variable {d d₀ D σ C : ℝ} {n : ℕ}

/-- Put iid readout noise into the field, invoke Gaussian recovery, then
subtract the noise in quadratic mean. All shifts are averaged after applying
the oracle with one and the same measurable predictor. -/
theorem predict_of_wave (hd : 0<d) (hd₀ : d<d₀) (D : ℝ)
    (hw : ∀ σ:ℝ,0≤σ → ∃ C : ℝ,0<C ∧ WavePredict (hd.trans hd₀) σ C) :
    ∃ C : ℝ,0<C ∧ Predict d (hd.trans hd₀) D C := by
  let τ := (stiffness (loosen d d₀))⁻¹+(noiseVar D:ℝ)
  have hτ : 0≤τ := by have := (loosen_ok hd hd₀).1; unfold τ stiffness; positivity
  obtain ⟨C,hC,hp⟩ := hw τ hτ
  refine ⟨2*C+2*(noiseVar D:ℝ),by positivity,?_⟩
  intro n b v hv
  obtain ⟨F,hF,h⟩ := hp b v hv
  refine ⟨F,hF,(penalty_bound b hd hd₀ D v hF).trans ?_⟩
  have : IsProbabilityMeasure (waveGaussian b (hd.trans hd₀) τ) := Order.geom_prob _
  have he : (∫⁻ y, penalty v F y ∂expand (waveGaussian b (hd.trans hd₀) τ)) ≤
        ENNReal.ofReal (C*∑i,(v i)^2) := by
    have hm : Measurable (fun z: Heights n × ℝ=>fun i=>z.1 i+z.2) := by fun_prop
    rw [expand, lintegral_map (penalty_meas v hF) hm,
      lintegral_prod_symm (fun z : Heights n × ℝ=>penalty v F (fun i=>z.1 i+z.2))
        ((penalty_meas v hF).comp hm).aemeasurable]
    exact le_trans (lintegral_mono h) (by simp)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ENNReal) by exact zero_le)) le_rfl) ?_
  rw [add_mul,mul_assoc,mul_assoc,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (show (0:ℝ)≤2 by norm_num), ENNReal.ofReal_mul (show (0:ℝ)≤2 by norm_num)]
  norm_num

#print axioms predict_of_wave
end Debye.Grid
