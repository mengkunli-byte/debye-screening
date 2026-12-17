import DBRatioInterp
import DBRatioWall
import DBGridChi
import DBRatioBudget

/-! # Uniform fourth moments for real volume means, from susceptibility

The scale factor 16 lets us use (s+t)^4 ≤ 8(s^4+t^4) with no asymptotic
series. All means are taken over whole, actual lattice squares. A square
touching the physical wall is enlarged inwards as necessary.
-/
open MeasureTheory Finset Filter
noncomputable section
namespace Debye.Grid
open Shell
variable {n k : ℕ} {d C A : ℝ}

def dyadicCost (d C : ℝ) := 4*C + 1440 * Real.exp (4096/stiffness d/2)

lemma dyadic_pos (d : ℝ) (hC : 0 ≤ C) : 0 < dyadicCost d C := by
  unfold dyadicCost
  positivity

lemma small_step (f : Heights n) (hd : 0 < d) (hA : 0 ≤ A)
    {J : ℝ} (hJ : 0 < J) (hk : 0 < k) (hC : 0 ≤ C)
    (hχ : (∫ x, (∑ i,x i*f i)^2 ∂(box n d A 0 .D).law) ≤ C*J^2*∑ i,f i^2)
    (hn : (∑ i,f i^2) ≤ 4/(k:ℝ)^2)
    (he : ∀ x,fieldSum f x^2 ≤ 4096 * (faceCost x + grad x)) :
    (box n d A 0 .D).fourth f ≤ dyadicCost d C * (J/k) := by
  have hp (x : Heights n) := dir_proxy x f hd A (he x)
  have h := grounded n d A 0 .D hd le_rfl (Or.inl rfl)
  apply RealBox.fourth_interp _ _ h (fun _ => hA) (by positivity)
    (div_nonneg (by norm_num) (stiffness_pos hd).le) hp
  simp only [fieldSum,mul_comm (f _)]
  apply (hχ.trans (mul_le_mul_of_nonneg_left hn (by positivity))).trans_eq
  field_simp

theorem dyadic_step {k : ℕ} (P : SquareBlock n k) (hd : 0 < d) (hA : 0 ≤ A)
    {J : ℝ} (hJ : 0 < J) (hk : 0 < k) (hC : 0 ≤ C)
    (hχ : ∀ f : Heights n, (∫ x, (∑ i,x i*f i)^2 ∂(box n d A 0 .D).law) ≤
      C*J^2*∑ i,f i^2) :
    (box n d A 0 .D).fourth P.vec ≤ 16 * dyadicCost d C * (J/k) := by
  have ht := dyadic_pos d hC
  by_cases he : n ≤ 16*k
  · refine (small_step P.vec hd hA hJ hk hC (hχ _) ?_
        (fun x => wall_source x P hk he)).trans ?_
    · rw [P.norm_vec,div_eq_mul_inv]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    · linarith only [mul_pos ht (show 0 < J/(k:ℝ) by positivity)]
  let Q := P.enlarge (show 16*k ≤ n by omega)
  have hf (x : Heights n) : fieldSum (P.vec-Q.vec) x ^ 2 ≤
      4096 * (faceCost x + grad x) := by
    apply (P.compare Q x hk (by omega) (P.enlarge_sub _ (by omega)) le_rfl).trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (faceCost_nn x)) (by norm_num)
  have h1 := small_step (P.vec-Q.vec) hd hA hJ hk hC (hχ _)
    (P.norm_diff Q hk (by omega)) hf
  have h2 := dyadic_step Q hd hA hJ (by omega) hC hχ
  have h := grounded n d A 0 .D hd le_rfl (Or.inl rfl)
  apply (RealBox.fourth_step _ _ _ h).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
  push_cast
  field_simp
  ring
termination_by n-k
decreasing_by omega

theorem GridChi.fourth {z bK : ℝ} (hχ : GridChi d z bK C)
    (hd : 0 < d) (hz : 0 ≤ z) (hC : 0 ≤ C) :
    ∀ᶠ Q in Square.exhaust, ∀ᶠ j in (atTop : Filter ℕ),
    ∀ k, j ≤ k → ∀ P : SquareBlock (order Q j) k,
    (stage d z bK Q j).fourth P.vec ≤ 16 * dyadicCost d C := by
  filter_upwards [hχ] with Q hQ
  filter_upwards [hQ,eventually_gt_atTop 0] with j hj hj'
  intro k hk P
  have hA : 0 ≤ act d z bK (mesh j) := by
    unfold act amplitude mesh
    positivity
  have hp : 0 < k := hj'.trans_le hk
  have he := dyadic_step P hd hA (Nat.cast_pos.mpr hj') hp hC hj
  exact he.trans <| mul_le_of_le_one_right (mul_nonneg (by norm_num) (dyadic_pos _ hC).le)
    ((div_le_one (by positivity : 0 < (k:ℝ))).mpr (by exact_mod_cast hk))

end Debye.Grid
