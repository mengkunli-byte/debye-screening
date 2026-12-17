import DBWaveLocal
/-! Exponentially weighted summation over stabilization scales. -/
noncomputable section
open Finset MeasureTheory
namespace Debye.Lift
open Grid

def decay (l : ℕ) := (19/20:ℝ)^l
lemma decay_pos (l : ℕ) : 0 < decay l := by unfold decay; positivity

lemma decay_sum (k : ℕ) : ∑ l ∈ range k, decay l ≤ 20 := by
  unfold decay
  rw [geom_sum_eq (by norm_num : (19:ℝ)/20 ≠ 1)]
  have hp : 0 ≤ ((19:ℝ)/20)^k := by positivity
  norm_num
  linarith

lemma scale_cost (l : ℕ) :
    congestion (2*l+6) * Real.exp (-(l:ℝ)) ≤ congestion 6 * (decay l)^2 := by
  induction l with
  | zero => simp [decay]
  | succ l ih =>
    have hl : congestion (2*(l+1)+6) ≤ (16/9) * congestion (2*l+6) := by
      unfold congestion
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) l]
    have he : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    rw [Nat.cast_succ,neg_add,Real.exp_add]
    calc
      _ ≤ (16/9 * congestion (2*l+6)) * (Real.exp (-(l:ℝ)) * (1/2)) :=
        mul_le_mul hl (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
          (by positivity) (by unfold congestion; positivity)
      _ = (8/9) * (congestion (2*l+6) * Real.exp (-(l:ℝ))) := by ring
      _ ≤ ((19/20:ℝ)^2) * (congestion 6*(decay l)^2) :=
        mul_le_mul (by norm_num) ih (by unfold congestion; positivity) (by positivity)
      _ = _ := by unfold decay; rw [pow_succ]; ring

lemma weighted_sum (k : ℕ) (g : ℕ → ℝ) :
    (∑ l ∈ range k, g l)^2 ≤ 20 * ∑ l ∈ range k, (g l)^2 / decay l := by
  have he (l : ℕ) : Real.sqrt (decay l)*(g l / Real.sqrt (decay l)) = g l :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (decay_pos l)).ne'
  have hc := sum_mul_sq_le_sq_mul_sq (range k) (fun l => Real.sqrt (decay l))
    (fun l => g l / Real.sqrt (decay l))
  simp only [he,div_pow,Real.sq_sqrt (decay_pos _).le] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (decay_sum _) (sum_nonneg
    fun l _ => div_nonneg (sq_nonneg _) (decay_pos l).le))

theorem layer_total {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (k : ℕ)
    (g : ℕ → Ω → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hi : ∀ l, Integrable (fun x => (g l x)^2) μ)
    (hg : ∀ l, (∫ x, (g l x)^2 ∂μ) ≤ b * (decay l)^2) :
    (∫ x, (∑ l ∈ range k,g l x)^2 ∂μ) ≤ 400*b := by
  let G (l : ℕ) (x : Ω) := (g l x)^2 / decay l
  have hI (l) : Integrable (G l) μ := (hi _).div_const _
  have hm (l) : (∫ x,G l x ∂μ) ≤ b * decay l := by
    unfold G
    rw [integral_div,div_le_iff₀ (decay_pos l),mul_assoc,←pow_two]
    exact hg _
  have hu := (integrable_finsetSum (range k) (fun l _ => hI l)).const_mul 20
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) hu
    (Filter.Eventually.of_forall fun x => weighted_sum k (fun l => g l x))).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun l _ => hI l)]
  have ha := (sum_le_sum (s:=range k) (fun l _ => hm l))
  rw [←mul_sum] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left (decay_sum k) hb]

end Debye.Lift
