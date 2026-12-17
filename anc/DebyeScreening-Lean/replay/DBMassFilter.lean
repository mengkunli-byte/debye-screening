import DBMassResolvent

/-! Deterministic relations between the Neumann polar and a narrow
low-pass filter. In particular the price of changing the polar is paid
on the smoothed energy, not on the point variances. -/
noncomputable section
open MeasureTheory Real Finset
namespace Debye.Mass
open RealBox Grid
variable {n : ℕ} {d h : ℝ}

def G (d h : ℝ) (i : Site n) : Heights n := (auxBox n d h).green i
def Y (d h : ℝ) (x : Heights n) : Heights n := fun i => fieldSum (G d h i) x
def J (d h t : ℝ) (x : Heights n) (i : Site n) := (auxBox n d t).polar (G d h i) x

lemma polar_transfer (d s t : ℝ) (x y : Heights n) :
    (auxBox n d t).polar x y = (auxBox n d s).polar x y + (t-s)*fieldSum x y := by
  unfold auxBox fieldSum
  rw [polar_lap,polar_lap]
  ring

lemma Y_eq (hd : 0 < d) (hh : 0 < h) (x : Heights n) :
    Y d h x = (auxBox n d h).solve (source x) := by
  funext i
  rw [solve_source _ (aux_ground hd hh)]
  exact sum_congr rfl fun j _ => by rw [green_symm _ (aux_ground hd hh) j i,mul_comm];rfl

lemma J_eq (hd : 0 < d) (hh : 0 < h) (t : ℝ) (x : Heights n) (i : Site n) :
    J d h t x i = x i + (t-h)*Y d h x i := by
  rw [J,polar_transfer d h t]
  have he : (auxBox n d h).polar (G d h i) x = x i :=
    polar_solve _ (aux_ground hd hh) (LinearMap.proj i) x
  rw [he];rfl

lemma J_alt (d h t : ℝ) (x : Heights n) (i : Site n) :
    J d h t x i = J d h 0 x i + t*Y d h x i := by
  unfold J
  rw [polar_transfer d 0 t,sub_zero];rfl

lemma mixed_polar (hd : 0 < d) (hh : 0 < h) (t : ℝ) (x : Heights n) :
    ∑ i,Y d h x i * J d h t x i = (auxBox n d t).q (Y d h x) := by
  rw [←polar_diag,polar_transfer d h t]
  have he : (auxBox n d h).polar (Y d h x) (Y d h x) = fieldSum x (Y d h x) := by
    rw [Y_eq hd hh,polar_solve _ (aux_ground hd hh),source_apply];rfl
  rw [he]
  simp only [J_eq hd hh,fieldSum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma bare_free_nonneg (hd : 0 < d) (x : Heights n) :
    0 ≤ (auxBox n d 0).q x := by
  rw [←polar_diag,auxBox,polar_lap,zero_mul,zero_add]
  exact mul_nonneg (by unfold stiffness;positivity) (grad_pos _)

lemma polar_drop (hd : 0 < d) (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t)
    (x : Heights n) :
    ∑ i,J d h 0 x i^2 ≤ ∑ i,J d h t x i^2 := by
  have e := mul_nonneg ht (bare_free_nonneg hd (Y d h x))
  rw [←mixed_polar hd hh 0,mul_sum] at e
  apply le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) e))
  rw [mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [J_alt d h t]; nlinarith only [sq_nonneg (t*Y d h x i)]

lemma polar_upper (hd : 0 < d) (hh : 0 < h) (t : ℝ) (x : Heights n) :
    ∑ i,J d h t x i^2 ≤ (∑ i,J d h 0 x i^2) + 2*t*(auxBox n d t).q (Y d h x) := by
  rw [← mixed_polar hd hh t,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [J_alt d h t]; nlinarith only [sq_nonneg (t*Y d h x i)]

end Debye.Mass
