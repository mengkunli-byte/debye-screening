import DBExpMark
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecialFunctions.Exponential

open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye

def expTrunc (n : ℕ) (x : ℂ) := ∑ m ∈ range n, x ^ m / m.factorial

theorem exp_real_sum (x : ℝ) :
    HasSum (fun m : ℕ => x^m/(m.factorial:ℝ)) (Real.exp x) := by
  simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, inv_mul_eq_div] using
    NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) x

theorem expTrunc_error (n : ℕ) (x : ℂ) :
    ‖Complex.exp x - expTrunc n x‖ ≤ (1/2:ℝ)^n * Real.exp (2 * ‖x‖) := by
  have h := (hasSum_nat_add_iff' n).mpr (exp_real_sum ‖x‖)
  have k := ((hasSum_nat_add_iff' n).mpr (exp_real_sum (2*‖x‖))).mul_left ((1/2:ℝ)^n)
  refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum x n).trans
    ((hasSum_le ?_ h k).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (sum_nonneg fun _ _ => by positivity)) (by positivity)))
  intro i
  simp only [mul_pow, one_div, inv_pow]
  rw [← mul_div_assoc, ← mul_assoc, pow_add (2:ℝ), mul_left_comm, inv_mul_cancel₀ (by positivity : (2:ℝ)^n ≠ 0), mul_one]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))) (by positivity)

lemma triangular_limit {α : Type} {l : Filter α} {F : α → ℂ} {z : ℂ}
    {f : ℕ → α → ℂ} {x : ℕ → ℂ} {A B : ℝ}
    (hv : ∀ n, Tendsto (f n) l (𝓝 (x n)))
    (he : ∀ n, ∀ᶠ i in l, ‖F i - f n i‖ ≤ (1/2:ℝ)^n * A)
    (hx : ∀ n, ‖z - x n‖ ≤ (1/2:ℝ)^n * B) : Tendsto F l (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs : Tendsto (fun n : ℕ => (1/2:ℝ)^n * (A+B)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).mul_const (A+B)
  obtain ⟨n,hn⟩ := (hs.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [he n,Metric.tendsto_nhds.mp (hv n) _ (half_pos hε)] with i hi hj
  simp only [dist_eq_norm]
  rw [dist_eq_norm] at hj
  have htri := norm_sub_le_norm_sub_add_norm_sub (F i) (f n i) z
  have htrj := norm_sub_le_norm_sub_add_norm_sub (f n i) (x n) z
  rw [norm_sub_rev (x n) z] at htrj
  linarith [hx n]
end Debye
