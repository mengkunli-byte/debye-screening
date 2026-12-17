import DBOnMesh
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.MeanInequalities

/-! Mesh-uniform scalar estimates for the inverse-distance kernels.
Only the restriction q<1 is needed. The bound with a wall singularity
uses the *tangential* component of the pair distance. -/
open Finset
noncomputable section
namespace Debye.Onsager
variable {q : ℝ} {n : ℕ}

def unitPower (q : ℝ) (n k : ℕ) := ((n:ℝ) / (k+1:ℝ)) ^ q
def cost (q : ℝ) := 2 / (1-q)

lemma step_power (hq : 0 ≤ q) (he : q < 1) (k : ℕ) :
    (1-q) / (k+1:ℝ)^q ≤ ((k+1:ℕ):ℝ)^(1-q) - (k:ℝ)^(1-q) := by
  have hx : 0 < (k:ℝ)+1 := by positivity
  have hp := Real.rpow_pos_of_pos hx q
  have H := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr he.le) hq
    (Nat.cast_nonneg (α := ℝ) k) hx.le (by ring)
  rw [Nat.cast_add,Nat.cast_one,Real.rpow_sub hx,Real.rpow_one,div_le_iff₀ hp,
    sub_mul,div_mul_cancel₀ _ hp.ne']
  linarith

lemma sum_power (hq : 0 ≤ q) (he : q < 1) (hn : 0 < n) :
    ∑ k ∈ range n, unitPower q n k ≤ (n:ℝ)/(1-q) := by
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hx (k : ℕ) (_ : k ∈ range n) :
      (1-q)*unitPower q n k ≤
        (n:ℝ)^q * (((k+1:ℕ):ℝ)^(1-q) - (k:ℝ)^(1-q)) := by
    rw [unitPower,Real.div_rpow h.le (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (step_power hq he k) (by positivity))
    apply le_of_eq; ring
  rw [le_div_iff₀ (sub_pos.mpr he),mul_comm,mul_sum]
  apply (sum_le_sum hx).trans
  rw [← mul_sum, sum_range_sub (fun k : ℕ => (k:ℝ)^(1-q)), Nat.cast_zero,
    Real.zero_rpow (sub_pos.mpr he).ne', sub_zero, ← Real.rpow_add h,
    add_sub_cancel, Real.rpow_one]

lemma fiber_card (n x k : ℕ) :
    #{i : Fin n | Nat.dist x i.val = k} ≤ 2 := by
  rw [← card_image_of_injective _ Fin.val_injective]
  have h : (univ.filter fun i : Fin n => Nat.dist x i.val = k).image Fin.val ⊆
      {x - k, x + k} := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have he := (mem_filter.mp hz).2
    unfold Nat.dist at he
    simp only [mem_insert,mem_singleton]
    omega
  exact (card_le_card h).trans (by by_cases he : x-k=x+k <;> simp [he])

def axis (q : ℝ) (x : ℕ) (y : Fin n) := unitPower q n (Nat.dist x y.val)

theorem axis_nonneg (q : ℝ) (x : ℕ) (y : Fin n) : 0 ≤ axis q x y := by
  unfold axis unitPower; positivity

theorem axis_sum (hq : 0 ≤ q) (he : q < 1) (x : ℕ) (hx : x < n) :
    ∑ y : Fin n, axis q x y ≤ cost q * n := by
  have hp (y : Fin n) (_ : y ∈ univ) : Nat.dist x y.val ∈ range n := by
    rw [mem_range]; unfold Nat.dist; omega
  have hs (k : ℕ) (_ : k ∈ range n) :
      ∑ y : Fin n with Nat.dist x y.val = k, axis q x y ≤ 2 * unitPower q n k := by
    have heq (y : Fin n) (hy : y ∈ univ.filter fun i => Nat.dist x i.val = k) :
        axis q x y = unitPower q n k := by rw [axis, (mem_filter.mp hy).2]
    rw [sum_congr rfl heq,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold unitPower; positivity)
    exact_mod_cast fiber_card n x k
  rw [← sum_fiberwise_of_maps_to hp]
  apply (sum_le_sum hs).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_power hq he (Nat.zero_lt_of_lt hx)) (by norm_num :
    (0:ℝ) ≤ 2)).trans
  unfold cost
  apply le_of_eq; ring

end Debye.Onsager
