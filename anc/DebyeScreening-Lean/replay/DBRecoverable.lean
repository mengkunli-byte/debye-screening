import DBCompass
import DBCloudAngle

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory ENNReal
noncomputable section
namespace Debye.Grid
variable {n m k L : ℕ} {d σ ε A:ℝ}

def Recoverable (hd:0<d) (σ:ℝ) :=
  ∃ m L:ℕ,∃ hm:0<m,4*m≤L ∧
    ∀ {n k:ℕ} (W:Pavement m L n k) (b:Site n),
      ∃ A:ℝ,∃ C:Compass m k,
        Lift.WitnessMoment (waveGaussian b hd σ) (W.slips hm C A) 300000

theorem recoverable (hd:0<d) (ht:d<1) (hσ:0≤σ) : Recoverable hd σ := by
  obtain ⟨A,δ,_,hδ,hround⟩ := Lift.round_mgf (incBudget d σ)
    (t:=2*402*congestion 4*300000) (by norm_num [congestion])
  let ε := min δ (δ/Real.pi)
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : Real.pi*ε ≤ δ := by
    rw [mul_comm, ← le_div_iff₀ Real.pi_pos]
    exact min_le_right _ _
  have he₂ : ε≤δ := min_le_left _ _
  obtain ⟨m,hm,L,hL,h⟩ := local_forecast hd ht hσ
    (fun e => Recovery.angle_forecast (e:=e) (by positivity) (by linarith)) ε he
  refine ⟨m,L,hm,hL,?_⟩
  intro n k W b
  have := wave_gaussian b hd hσ
  obtain ⟨C,hP,hG⟩ := W.compass_of_chart hm (waveGaussian b hd σ) (ε:=ε)
    (fun i => h b _ (W.buffer i) _ (W.translated i))
  refine ⟨A,C,Lift.witness_of_edge hσ hm W.spread (W.slips_meas hm C A)
       (W.slips_local hm C A) ?_⟩
  intro e he
  let f := incL (W.T e.1) (W.a e)
  have hp (i) := (hP i).trans (ENNReal.ofReal_le_ofReal he₁)
  have hg := (hG e).trans (ENNReal.ofReal_le_ofReal he₂)
  have hx := hround f.continuous_of_finiteDimensional.measurable
    (W.heading_meas hm C e.1) (W.heading_meas hm C e.2)
    (fun s _ => wave_abs_mgf _ hd hσ f (incL_var (W.translated _) hm b hd hσ _) s)
    (fun _ => lag_bound _ _) (fun _ => lag_bound _ _) (hp _) (hp _) hg
  simp only [Pavement.slips, W.centre_inc e he]
  exact hx

namespace Pavement

variable (W:Pavement m L n k) (hm:0<m) (C:Compass m k) (A:ℝ)
variable {b:Site n} {hd:0<d}
def directionFee : ℝ := 6432*congestion 3*Real.pi^2

def aggregate (μ:Measure (Heights n)) (f:Site k→ Heights n→ℝ) (v:Heights k)
  (x: Heights n) := ∑ i,v i * (f i x - ∫ y, f i y ∂μ)

lemma aggregate_int (μ:Measure (Heights n)) [IsProbabilityMeasure μ]
    (f:Site k→ Heights n→ℝ) (hi:∀ i,MemLp (f i) 2 μ) (v:Heights k) :
    Integrable (fun x => (aggregate μ f v x)^2) μ :=
  (memLp_finsetSum univ (f:=fun i x => v i * (f i x - ∫ y,f i y ∂μ)) (p:=2)
      (fun i _ => ((hi i).sub (memLp_const _)).const_mul _)).integrable_sq

lemma heading_risk (hσ:0≤σ) (v:Heights k) :
    Integrable (fun x => (aggregate (waveGaussian b hd σ) (W.heading hm C) v x)^2) (waveGaussian b hd σ) ∧
    (∫ x,(aggregate (waveGaussian b hd σ) (W.heading hm C) v x)^2 ∂waveGaussian b hd σ) ≤
      directionFee*∑ i,v i^2 := by
  let μ := waveGaussian b hd σ
  have : IsGaussian μ := wave_gaussian b hd hσ
  have hp (i:Site k) : MemLp (W.heading hm C i) 2 μ :=
    MemLp.of_bound (W.heading_meas hm C i).aestronglyMeasurable Real.pi
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (lag_bound _ _))
  refine ⟨aggregate_int μ _ hp v,?_⟩
  have hl (i:Site k) : InPatch (W.p i) (m*3) (fun x => v i * W.heading hm C i x) := by
    rw [Nat.mul_comm];intro x y z h;dsimp;rw [W.heading_local hm C i x y z h]
  have hv := (W.spread 3 (by decide)).variance (by norm_num [congestion])
    (by omega) b hd hσ hl (fun i => (W.heading_meas hm C i).const_mul (v i))
      (fun i => (hp i).const_mul (v i))
  simp only [integral_const_mul,←mul_sub] at hv
  refine hv.trans ?_
  unfold directionFee
  rw [mul_assoc _ (Real.pi^2), mul_sum _ _ (Real.pi^2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num [congestion])
  apply sum_le_sum;intro i _
  have hi : Integrable (fun y => (v i*W.heading hm C i y)^2) μ :=
    ((hp i).const_mul _).integrable_sq
  refine (integral_mono hi (integrable_const (Real.pi^2*v i^2)) ?_).trans_eq (by simp)
  intro x;dsimp;rw [mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((lag_bound _ _).trans (le_abs_self _)))
    (sq_nonneg _)

def kinks (i:Site k) (x: Heights n) : ℝ := Lift.R (W.slips hm C A x) i

lemma kinks_risk (hσ:0≤σ)
    (h:Lift.WitnessMoment (waveGaussian b hd σ) (W.slips hm C A) 300000) (v:Heights k) :
    Integrable (fun x => (aggregate (waveGaussian b hd σ) (W.kinks hm C A) v x)^2) (waveGaussian b hd σ) ∧
    (∫ x,(aggregate (waveGaussian b hd σ) (W.kinks hm C A) v x)^2 ∂waveGaussian b hd σ) ≤
      Lift.riskCost*∑ i,v i^2 := by
  have := wave_gaussian b hd hσ
  refine ⟨aggregate_int _ _ ?_ v, h.risk hσ le_rfl hm W.spread W.smooth
    (W.slips_meas hm C A) (W.slips_local hm C A) v⟩
  intro i
  have hi := (h.global (W.slips_meas hm C A) (p:=2) (by decide) (by norm_num) i).1
  have hf : Measurable (W.kinks hm C A i) :=
    (measurable_of_countable (fun d:Lift.Data k => (Lift.R d i:ℝ))).comp
      (W.slips_meas hm C A)
  exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr (by simpa [kinks] using hi)

def debias (μ:Measure (Heights n)) (i:Site k) (θ:Site n→ℂ) : ℝ :=
  W.stitched hm C A i θ - (∫x,W.heading hm C i x ∂μ) -
    2*Real.pi*(∫x,W.kinks hm C A i x ∂μ)

lemma debias_meas (μ:Measure (Heights n)) (i:Site k) :
    Measurable (W.debias hm C A μ i) :=
  ((W.stitched_meas hm C A i).sub_const _).sub_const _

lemma debias_eq (μ:Measure (Heights n)) (w:Heights k) (x:Heights n) (t:ℝ) :
    ∃u:ℤ,(∑i,w i*W.debias hm C A μ i (Sensor.wrap (fun j=>x j+t))) =
       (∑i,w i*W.centre i x) +
       aggregate μ (W.heading hm C) w x + 2*Real.pi * aggregate μ (W.kinks hm C A) w x +
       (∑i,w i)*(t+2*Real.pi*u) := by
  obtain ⟨u,hu⟩ := W.stitched_eq hm C A x t
  refine ⟨u,?_⟩
  unfold aggregate debias
  rw [mul_sum, sum_mul,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  rw [hu]
  unfold kinks;ring

end Pavement

end Debye.Grid

