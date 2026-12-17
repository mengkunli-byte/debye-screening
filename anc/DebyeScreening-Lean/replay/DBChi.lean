import DBWaveGlue
import DBPaveResidual
import DBWaveTransfer
import DBOracleBulk
/-! Recovery and susceptibility without unresolved inputs. The prices are
finite but not optimized, and depend on d and the activity scale. -/
open MeasureTheory Filter
noncomputable section
namespace Debye.Grid
variable {d d₀ z bK : ℝ}

theorem wave_predict (hd:0<d) (ht:d<1) (σ:ℝ) (hσ:0≤σ) :
    ∃ C:ℝ, 0<C ∧ WavePredict hd σ C := by
  refine wave_of_residual hd ht hσ ?_
  intro m L hm hL
  exact ⟨residualCost d σ L,fun W b v => W.residual hm hL b hd hσ v⟩

theorem predict (hd:0<d) (hh:d<d₀) (ht:d₀<1) (D:ℝ) :
    ∃ C:ℝ, 0<C ∧ Predict d (hd.trans hh) D C :=
  predict_of_wave hd hh D (wave_predict (hd.trans hh) ht)

theorem sloss (hd:0<d) (ht:d<1) (hz:0<z) (bK:ℝ) :
    ∃ C:ℝ, 0<C ∧ SLoss d z bK C := by
  let d₀ := (d+1)/2
  have hh : d<d₀ := by dsimp [d₀];linarith
  have ht₀ : d₀<1 := by dsimp [d₀];linarith
  obtain ⟨C,hC,h⟩ := predict hd hh ht₀ (targetVariance d d₀ z bK)
  exact ⟨foldFactor d C, by unfold foldFactor stiffness;positivity,
    h.to_sloss hd hh ht₀ hz hC.le⟩

theorem chi (hd:0<d) (ht:d<1) (hz:0<z) (bK:ℝ) :
    ∃ C:ℝ, 0<C ∧ NeutralChi d z bK C ∧ AngleRisk d z bK ∧ GridChi d z bK (2*C) := by
  obtain ⟨C,hC,h⟩ := sloss hd ht hz bK
  exact ⟨C,hC,h.neutral,h.angle hd,h.neutral.to_whole.to_dir hd hz.le⟩

#print axioms wave_predict
#print axioms predict
#print axioms sloss
#print axioms chi
end Debye.Grid

