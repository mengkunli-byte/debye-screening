import DBOnBridge
/-! Uniform square mass of a single discrete logarithmic capacitor.
This controls a nonzero continuum mass without changing the exponent. -/

open Finset Real
noncomputable section
namespace Debye.Slits
open Grid Onsager Shell
variable {n k : ℕ} {q : ℝ}


lemma trial_axis {r : ℕ} (hr : 0<r) (hh : r≤n) (x y : Site n) :
    trial r x y ^ 2 ≤ 32 * axis (1/2) x.1.val y.1 := by
  let D : ℝ := xgap x y
  let E : ℝ := radiusSq (xgap x y) (ygap x y)
  let U := (n:ℝ)/(D+1)
  have hN : 0 < (n:ℝ) := by exact_mod_cast hr.trans_le hh
  have hd : 0 ≤ D := Nat.cast_nonneg _
  have hu : 0 < U := by unfold U;positivity
  have he : 1 ≤ E := le_max_left _ _
  have hs : D^2 ≤ E := le_max_of_le_right (le_add_of_nonneg_right (sq_nonneg _))
  have hc : ((D+1)/2)^2 ≤ E := by nlinarith only [he,hs,sq_nonneg (D-1)]
  have hl : log ((D+1)/2) ≤ log E/2 := by
    have := log_le_log (by positivity) hc
    rw [log_pow] at this
    norm_num at this
    linarith
  have ht : log r - log E/2 ≤ log (2*U) := by
    have hf := log_le_log (by positivity : 0 < (r:ℝ)) (show (r:ℝ) ≤ n by exact_mod_cast hh)
    rw [show 2*U = (n:ℝ)/((D+1)/2) by unfold U;field_simp,
      Real.log_div hN.ne' (by positivity)]
    exact sub_le_sub hf hl
  have hs' : trial r x y ≤ (2*U)^((1:ℝ)/4)/(1/4) :=
    max_le (by positivity) (ht.trans (log_le_rpow_div (by positivity) (by norm_num)))
  have hq := pow_le_pow_left₀ (trial_nonneg _ _ _) hs' 2
  rw [div_pow,←Real.rpow_mul_natCast (by positivity),
    show (1:ℝ)/4*(↑(2:ℕ):ℝ)=1/2 by norm_num,Real.mul_rpow (by norm_num) hu.le] at hq
  have hw : (2:ℝ) ^ ((1:ℝ)/2) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1:ℝ)/2 ≤ 1)
  have hw' := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ U^((1:ℝ)/2))
  change _ ≤ 32 * U^((1:ℝ)/2)
  exact hq.trans ((div_le_iff₀ (by norm_num)).mpr (hw'.trans_eq (by ring)))

theorem trial_sq_sum {r : ℕ} (hr : 0<r) (hh : r≤n) (x : Site n) :
    (∑ y, trial r x y ^ 2) ≤ 128 * (n:ℝ)^2 := by
  apply (sum_le_sum (s:=univ) (fun y _ => trial_axis hr hh x y)).trans
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  have he := axis_sum (q:=(1:ℝ)/2) (by norm_num) (by norm_num) _ x.1.isLt
  norm_num [cost] at he
  nlinarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)]

end Debye.Slits
