import DBPotFrullani
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! # Exact square-lattice dispersion relation -/
open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Debye.Pot

def spread (t : ℝ) := 2*sin (t/2)*sqrt (1 + sin (t/2)^2)
def root (t : ℝ) := (2-cos t) + spread t
def speed (t : ℝ) := log (root t)

lemma spread_cont : Continuous spread := by unfold spread; fun_prop
lemma root_cont : Continuous root := by unfold root spread; fun_prop

variable {t : ℝ}
lemma spread_sq (t : ℝ) : (2-cos t)^2 - (spread t)^2 = 1 := by
  have hh := sin_sq_eq_half_sub (t/2)
  rw [show 2*(t/2)=t by ring] at hh
  have he : cos t = 1 - 2*sin (t/2)^2 := by linarith
  unfold spread
  rw [mul_pow,Real.sq_sqrt (by positivity),he]
  ring

lemma spread_est (ht : 0 < t) (ht' : t ≤ π) :
    t/2 ≤ spread t ∧ spread t ≤ 2*t ∧ |spread t-t| ≤ t^2 := by
  let u := sin (t/2)
  have hu : t/4 ≤ u := by
    apply le_trans _ (mul_le_sin (x:=t/2) (by positivity) (by linarith))
    rw [div_mul_eq_mul_div,le_div_iff₀ pi_pos]
    nlinarith [pi_lt_four]
  have h0 : 0 ≤ u := by linarith
  have h1 : u ≤ 1 := sin_le_one _
  have h2 : u ≤ t/2 := sin_le (by positivity)
  have h3 : t/2-(t/2)^3/6 ≤ u := sin_ge_sub_cube (by positivity)
  let v := sqrt (1+u^2)
  have hp : 0 ≤ v := sqrt_nonneg _
  have hv : v^2 = 1+u^2 := sq_sqrt (by positivity)
  have hv1 : 1 ≤ v := by nlinarith
  have hv2 : v ≤ 1+u := by nlinarith
  change t/2 ≤ 2*u*v ∧ 2*u*v ≤ 2*t ∧ |2*u*v-t| ≤ t^2
  refine ⟨by nlinarith,by nlinarith,abs_le.mpr ⟨?_,?_⟩⟩
  · nlinarith [mul_le_mul_of_nonneg_left (ht'.trans pi_lt_four.le) (sq_nonneg t)]
  · nlinarith [mul_le_mul_of_nonneg_left hv2 h0,pow_le_pow_left₀ h0 h2 2]

lemma root_est (ht : 0 < t) (ht' : t ≤ π) :
    t/2 ≤ root t-1 ∧ root t-1 ≤ 4*t ∧ |root t-1-t| ≤ 2*t^2 := by
  obtain ⟨hs,hu,he⟩ := spread_est ht ht'
  have hx := one_sub_sq_div_two_le_cos (x:=t)
  have hy := cos_le_one t
  obtain ⟨ha,hb⟩ := abs_le.mp he
  unfold root
  refine ⟨by linarith, by nlinarith [ht'.trans pi_lt_four.le],abs_le.mpr ⟨?_,?_⟩⟩ <;>
    nlinarith

lemma root_pos (ht : 0 < t) (ht' : t ≤ π) : 0 < root t := by
  linarith [(root_est ht ht').1]

lemma spread_pos (ht : 0 < t) (ht' : t ≤ π) : 0 < spread t := by
  linarith [(spread_est ht ht').1]

lemma speed_est (ht : 0 < t) (ht' : t ≤ π) :
    t/40 ≤ speed t ∧ |speed t-t| ≤ 18*t^2 := by
  obtain ⟨hl,hu,he⟩ := root_est ht ht'
  obtain ⟨ha,hb⟩ := abs_le.mp he
  have hp := root_pos ht ht'
  have hq : (root t-1)/root t ≤ speed t := by
    rw [speed,sub_div,div_self hp.ne',one_div]
    exact one_sub_inv_le_log_of_pos hp
  refine ⟨le_trans ?_ hq,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [le_div_iff₀ hp]
    have ht₁ : root t ≤ 20 := by linarith [pi_lt_four]
    nlinarith
  · have hj : root t-1-(root t-1)^2 ≤ speed t := by
      apply le_trans _ hq
      rw [le_div_iff₀ hp]
      nlinarith [pow_nonneg (show 0 ≤ root t-1 by linarith) 3]
    nlinarith [pow_le_pow_left₀ (show 0 ≤ root t-1 by linarith) hu 2]
  · unfold speed; nlinarith [log_le_sub_one_of_pos hp]

lemma speed_pos (ht : 0 < t) (ht' : t ≤ π) : 0 < speed t := by
  linarith [(speed_est ht ht').1]

lemma relation (ht : 0 < t) (ht' : t ≤ π) :
    exp (speed t) = 2-cos t+spread t ∧ exp (-speed t) = 2-cos t-spread t := by
  rw [exp_neg,speed,exp_log (root_pos ht ht')]
  refine ⟨rfl, inv_eq_of_mul_eq_one_right ?_⟩
  unfold root
  nlinarith only [spread_sq t]

end Debye.Pot
