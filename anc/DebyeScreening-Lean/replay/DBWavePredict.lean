import DBOracleTransfer
import DBWave

/-! The only input from reconstruction. It concerns the noisy Gaussian
field itself and its arbitrary constant shifts, with no tilt. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid

def WavePredict {d:ℝ} (hd:0<d) (σ C:ℝ) : Prop :=
  ∀ {n:ℕ} (b:Site n) (v:Heights n), ((∑ i,v i)=0 ∨ (∑ i,v i)=1) →
    ∃ F:(Site n→ℂ)→ℝ, Measurable F ∧ ∀ t:ℝ,
      (∫⁻ x, ENNReal.ofReal (chargeLoss (∑ i,v i)
        (fieldSum v (fun i=>x i+t) - F (Sensor.wrap (fun i=>x i+t)))) ∂waveGaussian b hd σ)
          ≤ ENNReal.ofReal (C*∑i,(v i)^2)

end Debye.Grid
