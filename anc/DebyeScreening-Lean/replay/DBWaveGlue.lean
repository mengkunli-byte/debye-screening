import DBTinyWave
import DBPaveCover
open Finset MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory ENNReal
noncomputable section
namespace Debye.Grid
variable {n N m k L:ℕ} {d σ:ℝ}

namespace Pavement
def largeFee (L:ℕ) (D:ℝ) :=
  6*D + (6*directionFee + 6*(2*Real.pi)^2*Lift.riskCost)*(21*(L:ℝ))^2

theorem pave_risk (W:Pavement m L n k) (hm:0<m) (hL:4*m≤L) (b:Site n)
    (hd:0<d) (hσ:0≤σ) (v:Heights n) (hv:(∑i,v i)=0 ∨ (∑i,v i)=1)
    (C:Compass m k) (A:ℝ) (hs:Lift.WitnessMoment (waveGaussian b hd σ) (W.slips hm C A) 300000)
    {D:ℝ}
    (hr:Integrable (fun x => (∑j, v j * (x j - W.centre (W.rep j) x))^2) (waveGaussian b hd σ) ∧
         (∫x,(∑j, v j * (x j - W.centre (W.rep j) x))^2 ∂waveGaussian b hd σ) ≤ D * ∑i,v i^2) :
    ∃ F:(Site n→ℂ)→ℝ, Measurable F ∧ ∀ t:ℝ,
      (∫⁻ x, ENNReal.ofReal (chargeLoss (∑ i,v i)
        (fieldSum v (fun i=>x i+t) - F (Sensor.wrap (fun i=>x i+t)))) ∂waveGaussian b hd σ)
          ≤ ENNReal.ofReal (largeFee L D*∑i,v i^2) := by
  let μ := waveGaussian b hd σ
  let w := W.bundle v
  let F (θ:Site n→ℂ) := ∑ i,w i*W.debias hm C A μ i θ
  refine ⟨F,Finset.measurable_sum _ fun i _ =>
    (W.debias_meas hm C A μ i).const_mul _,fun t => ?_⟩
  have h1 := W.heading_risk hm C (b:=b) (hd:=hd) hσ w
  have h2 := W.kinks_risk hm C A hσ hs w
  let B := 6*directionFee + 6*(2*Real.pi)^2*Lift.riskCost
  have hb : 0 ≤ B := by
    have := Lift.riskCost_pos
    have hc : 0 < directionFee := by unfold directionFee congestion;positivity
    unfold B;positivity
  refine le_trans (loss_average (f:=fun x=>fieldSum v (fun i=>x i+t) -
     F (Sensor.wrap (fun i=>x i+t))) hv ?_ hr h1 h2) (ENNReal.ofReal_le_ofReal ?_)
  · intro x
    obtain ⟨u,hu⟩ := W.debias_eq hm C A μ w x t
    refine ⟨u,?_⟩
    have hx : (∑i,w i*W.centre i x)=∑j,v j*W.centre (W.rep j) x :=
       W.bundle_eval v (fun i => W.centre i x)
    have hw : ∑i,w i = ∑j,v j := W.bundle_sum v
    rw [hx,hw] at hu
    dsimp only [F]; rw [hu]
    simp only [fieldSum,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul]
    unfold μ;ring
  · have hk : B*(∑i,w i^2) ≤ B*((21*(L:ℝ))^2 * ∑ j,(v j)^2) :=
       mul_le_mul_of_nonneg_left (W.bundle_sq (by omega) v) hb
    unfold B at hk
    unfold largeFee;linarith

end Pavement

theorem wave_of_residual (hd:0<d) (ht:d<1) (hσ:0≤σ)
    (hprice: ∀ m L:ℕ,0<m → 4*m≤L → ∃ D:ℝ,
      ∀ {n k:ℕ} (W:Pavement m L n k) (b:Site n) (v:Heights n),
       Integrable (fun x => (∑j, v j * (x j - W.centre (W.rep j) x))^2) (waveGaussian b hd σ) ∧
         (∫x,(∑j, v j * (x j - W.centre (W.rep j) x))^2 ∂waveGaussian b hd σ) ≤ D * ∑i,v i^2) :
    ∃ C:ℝ, 0<C ∧ WavePredict hd σ C := by
  obtain ⟨m,L,hm,hL,h⟩ := recoverable hd ht hσ
  obtain ⟨N,hN⟩ := Pavement.exist hm hL
  obtain ⟨D,hr⟩ := hprice m L hm hL
  let C := max 1 (max (Pavement.largeFee L D) (tinyPrice d σ N))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro n b v hv
  rcases le_total n N with hn|hn
  · refine ⟨fun _=>0,measurable_const,fun t => (tiny_wave b hd hσ v hv hn t).trans ?_⟩
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  obtain ⟨k,⟨W⟩⟩ := hN n hn
  obtain ⟨A,U,hs⟩ := h W b
  obtain ⟨F,hF,hb⟩ := W.pave_risk hm hL b hd hσ v hv U A hs (hr W b v)
  refine ⟨F,hF,fun t => (hb t).trans ?_⟩
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))

end Debye.Grid

