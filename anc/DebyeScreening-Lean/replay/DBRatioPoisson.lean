import DBGrid

/-! An explicit strict discrete superharmonic barrier in a half-plane.
Coordinates are in lattice units; the pole lies two rows behind the wall.
The proof is the exact rational identity, not a continuum approximation. -/
open Finset
noncomputable section
namespace Debye.Grid.Poisson

def cap (x y : ℝ) : ℝ := (4 * (y+1)) / (x^2+(y+2)^2)

@[simp] theorem at_pole : cap 0 0 = 1 := by norm_num [cap]

theorem nonneg {x y : ℝ} (hy : 0 ≤ y) : 0 ≤ cap x y := by unfold cap; positivity

theorem upper {x y : ℝ} (hy : 0 ≤ y) :
    cap x y * (1+max |x| y) ≤ 8 := by
  rw [cap,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rcases le_total |x| y with hh|hh
  · rw [max_eq_right hh]
    nlinarith only [sq_nonneg x,sq_nonneg y,hy]
  rw [max_eq_left hh]
  nlinarith only [sq_nonneg x,sq_nonneg (|x|-y-1),sq_abs x,sq_nonneg y,hy]

set_option maxHeartbeats 800000 in
theorem super (x y : ℝ) (hy : 0 ≤ y) :
    cap (x+1) y + cap (x-1) y + cap x (y+1) + cap x (y-1) < 4 * cap x y := by
  have h : 0 < y-1+2 := by linarith
  unfold cap
  rw [add_assoc,add_assoc,←add_assoc (_/_) (_/_) (_/_)]
  field_simp
  apply sub_pos.mp
  ring_nf
  positivity

end Debye.Grid.Poisson
