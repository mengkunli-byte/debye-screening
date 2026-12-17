import DBStencil
import DBSmoothUpper
/-! # A discrete product commutator estimate
Only uniform convergence of the potential on the transition annulus is
used; no lattice gradients of that potential need be approximated. -/
open Finset Filter Topology
noncomputable section
namespace Debye.Grid

variable {n : ℕ}

def bracket (χ U u : Heights n) := form U (χ*u) - form (χ*U) u

lemma bracket_edge (χ U u : Heights n) :
    bracket χ U u = ∑ e ∈ bonds n,
      (χ e.1-χ e.2) * (U e.1*u e.2-U e.2*u e.1) := by
  simp only [bracket,form,← sum_sub_distrib,Pi.mul_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma bracket_sub (χ U V u : Heights n) :
    bracket χ U u - bracket χ V u = bracket χ (U-V) u := by
  simp only [bracket_edge,Pi.sub_apply,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

def edgeCost (χ U : Heights n) := ∑ e ∈ bonds n, (χ e.1-χ e.2)^2 * U e.1 * U e.2

lemma bracket_self (χ U : Heights n) :
    bracket χ U (χ*U) = -edgeCost χ U := by
  simp only [bracket_edge,edgeCost,Pi.mul_apply,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma bracket_transfer (χ U u : Heights n) :
    bracket χ U u = (∑ i, Δ0 χ i * (U i*u i)) -
      ∑ e ∈ bonds n, (χ e.1-χ e.2) * (U e.1+U e.2) * (u e.1-u e.2) := by
  rw [bracket_edge]
  have he := Δ0_pair χ (U*u)
  simp only [Pi.mul_apply] at he
  rw [←he]
  simp only [form,← sum_sub_distrib,Pi.mul_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma bounded_bracket {χ U : Heights n} {τ D : ℝ}
    (hU : ∀ i, |U i| ≤ τ) (hc : ∀ i, |Δ0 χ i| ≤ D) (u : Heights n) :
    |bracket χ U u| ≤
      τ * (D * (∑ i, |u i|) + Shell.grad χ + Shell.grad u) := by
  rw [bracket_transfer,add_assoc,mul_add]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [← mul_assoc,mul_sum]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_mul,← mul_assoc,mul_comm τ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hc i) (hU i) (abs_nonneg _) ((abs_nonneg _).trans (hc i))) (abs_nonneg _)
  · simp only [Shell.grad,Shell.diffCost,← sum_add_distrib,mul_sum]
    apply le_trans (abs_sum_le_sum_abs _ _)
    refine sum_le_sum fun e _ => ?_
    rw [abs_mul,abs_mul,mul_right_comm,mul_comm]
    have hp := (abs_add_le _ _).trans (add_le_add (hU e.1) (hU e.2))
    apply (mul_le_mul_of_nonneg_right hp (by positivity)).trans
    rw [← two_mul,mul_comm 2, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ((abs_nonneg _).trans (hU e.1))
    nlinarith only [sq_nonneg (|χ e.1-χ e.2| - |u e.1-u e.2|),
      sq_abs (χ e.1-χ e.2),sq_abs (u e.1-u e.2)]

def Touch (χ : Heights n) (i : Site n) :=
   ∃ j, (step i j ∨ step j i) ∧ χ i ≠ χ j

lemma local_bracket {χ U : Heights n} {τ D : ℝ} (hτ : 0 ≤ τ)
    (hU : ∀ i, Touch χ i → |U i| ≤ τ) (hc : ∀ i, |Δ0 χ i| ≤ D) (u : Heights n) :
    |bracket χ U u| ≤ τ * (D * (∑ i, |u i|) + Shell.grad χ + Shell.grad u) := by
  classical
  let V i := if Touch χ i then U i else 0
  have he : bracket χ U u = bracket χ V u := by
    rw [bracket_edge,bracket_edge]
    refine sum_congr rfl fun e he => ?_
    by_cases h : χ e.1 = χ e.2
    · rw [h,sub_self,zero_mul,zero_mul]
    have h₁ : Touch χ e.1 := ⟨e.2,Or.inl (mem_bonds e |>.mp he),h⟩
    have h₂ : Touch χ e.2 := ⟨e.1,Or.inr (mem_bonds e |>.mp he),Ne.symm h⟩
    simp only [V,ite_eq_left h₁,ite_eq_left h₂]
  rw [he]
  apply bounded_bracket _ hc
  intro i
  unfold V
  split
  next h => exact hU i h
  · simpa using hτ

lemma edge_compare {χ U V : Heights n} {τ M : ℝ}
    (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hU : ∀ i, Touch χ i → |U i-V i| ≤ τ)
    (hV : ∀ i, |V i| ≤ M) :
    |edgeCost χ U - edgeCost χ V| ≤ τ*(2*M+τ)*Shell.grad χ := by
  simp only [edgeCost,Shell.grad,Shell.diffCost,mul_sum,← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun e he => ?_)
  by_cases h : χ e.1 = χ e.2
  · simp [h]
  have h₁ := hU e.1 ⟨e.2,Or.inl (mem_bonds e |>.mp he),h⟩
  have h₂ := hU e.2 ⟨e.1,Or.inr (mem_bonds e |>.mp he),Ne.symm h⟩
  have h₃ := (abs_sub_abs_le_abs_sub (U e.2) (V e.2)).trans h₂
  have hb : |U e.1*U e.2 - V e.1*V e.2| ≤ τ*(2*M+τ) := by
    rw [show U e.1*U e.2 - V e.1*V e.2 = (U e.1-V e.1)*U e.2+V e.1*(U e.2-V e.2) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have ha : |U e.2| ≤ M+τ := by linarith [hV e.2]
    exact (add_le_add (mul_le_mul h₁ ha (abs_nonneg _) hτ)
      (mul_le_mul (hV e.1) h₂ (abs_nonneg _) hM)).trans_eq (by ring)
  rw [mul_assoc,mul_assoc ((χ e.1-χ e.2)^2),← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end Debye.Grid
