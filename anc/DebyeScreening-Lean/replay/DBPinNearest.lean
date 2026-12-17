import DBMassWinding
import Mathlib.Analysis.Real.Pi.Bounds

/-! The wrong integer can be charged to an ordinary second moment, a
bounded angular risk, and a high moment only of the sampling noise. -/
open Real
noncomputable section
namespace Debye.Pins
open Cross

def nearest (s : ℝ) := s-principal (π/4) s

lemma nearest_meas : Measurable nearest :=
  measurable_id.sub (principal_meas _)

lemma nearest_add (x : ℝ) (j : ℤ) : nearest (x+2*π*j) = nearest x + 2*π*j := by
  unfold nearest
  rw [show 2*π=8*(π/4) by ring,principal_shift (by positivity)]
  ring

lemma near_int {x b e : ℝ} (hx : |principal (π/4) x| < 1)
    (hb : |b| < 1) (he : |e| < 1) :
    x - nearest (x+b+e) = principal (π/4) x := by
  obtain ⟨hx₁,hx₂⟩ := abs_lt.mp hx
  obtain ⟨hb₁,hb₂⟩ := abs_lt.mp hb
  obtain ⟨he₁,he₂⟩ := abs_lt.mp he
  have hy := abs_le.mp (Mass.reduced (x+b+e))
  unfold nearest principal at *
  rcases lt_trichotomy (wind (π/4) x) (wind (π/4) (x+b+e)) with h|h|h
  · have hp : (wind (π/4) x:ℝ)+1 ≤ (wind (π/4) (x+b+e):ℝ) := by
      exact_mod_cast (show wind (π/4) x+1 ≤ wind (π/4) (x+b+e) by omega)
    linarith [mul_le_mul_of_nonneg_left hp pi_pos.le,pi_gt_three]
  · rw [h];ring
  · have hp : (wind (π/4) (x+b+e):ℝ)+1 ≤ (wind (π/4) x:ℝ) := by
      exact_mod_cast (show wind (π/4) (x+b+e)+1 ≤ wind (π/4) x by omega)
    linarith [mul_le_mul_of_nonneg_left hp pi_pos.le,pi_gt_three]

lemma nearest_bound (x b e : ℝ) :
    (x-nearest (x+b+e))^2 ≤ 512 * ((1-cos x) + b^2 + e^12) := by
  have hc : 0 ≤ 1-cos x := sub_nonneg.mpr (cos_le_one _)
  have h : (principal (π/4) x)^2 ≤ 8 * (1-cos x) := by
    refine (Mass.principal_cos _).trans (mul_le_mul_of_nonneg_right ?_ hc)
    nlinarith [pi_pos,pi_lt_four]
  by_cases hr : 1 ≤ (principal (π/4) x)^2 + b^2 + e^12
  · have hm : (principal (π/4) (x+b+e))^2 ≤ 16 := by
      nlinarith [sq_abs (principal (π/4) (x+b+e)),Mass.reduced (x+b+e),
        abs_nonneg (principal (π/4) (x+b+e)),pi_lt_four]
    have he : e^2 ≤ 1+e^12 := by
      rcases le_total (e^2) 1 with he|he
      · exact he.trans (le_add_of_nonneg_right (by positivity))
      · have hs := pow_le_pow_right₀ he (show 1 ≤ 6 by decide)
        rw [pow_one,←pow_mul] at hs
        norm_num at hs
        linarith
    unfold nearest
    set v := principal (π/4) (x+b+e)
    have hl : (x - (x + b + e - v))^2 ≤ 3*(b^2+e^2+v^2) := by
      nlinarith [sq_nonneg (b-e),sq_nonneg (b+v),sq_nonneg (e+v)]
    linarith only [h,hr,hm,he,hl,hc,sq_nonneg b,show 0 ≤ e^12 by positivity]
  · have he : e^2 < 1 := by
      by_contra! he
      have hs := one_le_pow₀ he (n:=6)
      rw [←pow_mul] at hs
      norm_num at hs
      linarith [sq_nonneg b,sq_nonneg (principal (π/4) x)]
    have ht : ∀ y : ℝ, y^2 < 1 → |y| < 1 := by
      intro y hy
      nlinarith [sq_abs y,abs_nonneg y]
    rw [near_int (ht _ (by linarith [sq_nonneg b,show 0 ≤ e^12 by positivity]))
      (ht _ (by linarith [sq_nonneg (principal (π/4) x),show 0 ≤ e^12 by positivity])) (ht e he)]
    linarith [sq_nonneg b,show 0 ≤ e^12 by positivity]

end Debye.Pins
