import DBBlockPoincare
import DBGreenBase
import DBOnUniform

/-! Physical, uniform mesh coercivity for the three discrete energies.
On a grounded frame each row pays at least its left endpoint; on a free
frame only the orthogonal complement of constants is controlled. -/
open Finset Filter Topology
noncomputable section
namespace Debye.Grid
open Shell

variable {n : ℕ}

def rimCost (b : Wall) (u : Heights n) :=
  ∑ i, (if b = .D then (groundedEnds i : ℝ) else 0) * (u i)^2

lemma cost_decomp (d : ℝ) (b : Wall) (u : Heights n) :
    (box n d 0 0 b).q u = stiffness d * (rimCost b u + grad u) := by
  rw [RealBox.q,rimCost,grad,mul_add,mul_sum,mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by
      by_cases hb : b = .D <;> simp [hb,box,mul_assoc]

lemma rim_nonneg (b : Wall) (u : Heights n) : 0 ≤ rimCost b u :=
  sum_nonneg fun i _ => mul_nonneg (by split <;> positivity) (sq_nonneg _)

lemma left_cost (u : Heights n) (j : Fin n) (hj : j.val=0) :
    (∑ r, (u (j,r))^2) ≤ rimCost .D u := by
  unfold rimCost
  simp only [ite_true]
  apply sum_le_sum_of_injOn (fun r => (j,r))
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  · exact subset_univ _
  · intro i _
    have h₁ : (1 : ℝ) ≤ groundedEnds (j,i) := by
      exact_mod_cast (show 1 ≤ groundedEnds (j,i) by
        simp only [groundedEnds,hj,ite_true]; omega)
    exact le_mul_of_one_le_left (sq_nonneg _) h₁
  · exact fun _ _ _ => by positivity

lemma grounded_mass (hn : 0 < n) (u : Heights n) :
    (∑ i, (u i)^2) ≤ 4*(n:ℝ)^2 * (rimCost .D u + grad u) := by
  let j : Fin n := ⟨0,hn⟩
  have he (i : Site n) :
      (u i)^2 ≤ 2*(u (j,i.2))^2 + (2*(n:ℝ))*budget u Prod.snd i.2 := by
    rcases i with ⟨i,r⟩
    change (u (i,r))^2 ≤ 2*(u (j,r))^2 + (2*(n:ℝ))*budget u Prod.snd r
    nlinarith only [row_grad u r i j,sq_nonneg (u (i,r)-2*u (j,r))]
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum,budget_sum]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := mul_le_mul_of_nonneg_left (left_cost u j rfl) (show 0 ≤ 2*(n:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ n^2 by nlinarith)
    (rim_nonneg .D u)
  nlinarith only [h₁,h₂,mul_nonneg (sq_nonneg (n:ℝ)) (rim_nonneg .D u),
    mul_nonneg (sq_nonneg (n:ℝ)) (grad_nonneg u)]

lemma coercive_sites (b : Wall) (hn : 0 < n) (u : Heights n) :
    (∑ i, (centerAt b u i)^2) ≤ 4*(n:ℝ)^2 * (rimCost b u + grad u) := by
  by_cases hb : b = .D
  · simpa [hb,centerAt] using grounded_mass hn u
  · simpa [centerAt,hb,centered,averageH,fullMean,rimCost,sq] using cell_poincare hn u

variable {q : Square} {d : ℝ}
theorem mass_coercive (hd : 0 < d) (b : Wall) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ u : Heights (order q N),
      mesh N ^2 * ∑ i,(centerAt b u i)^2 ≤ C * (box (order q N) d 0 0 b).q u := by
  have hk : 0 < stiffness d := by unfold stiffness; positivity
  have hr := q.pos
  refine ⟨4*(2*q.radius+1)^2/stiffness d, by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN u
  rw [cost_decomp,← mul_assoc,div_mul_cancel₀ _ hk.ne']
  apply (mul_le_mul_of_nonneg_left (coercive_sites b (order_pos q N) u) (sq_nonneg _)).trans
  rw [← mul_assoc,show mesh N ^ 2 * (4*(order q N:ℝ)^2) =
    4*((order q N:ℝ)*mesh N)^2 by ring]
  have h₁ := pow_le_pow_left₀ (show 0 ≤ (order q N:ℝ)*mesh N by unfold mesh; positivity)
    (mesh_len q hN).2 2
  exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (rim_nonneg _ _) (grad_nonneg _))

theorem mass_abs (hd : 0 < d) (b : Wall) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, ∀ u : Heights (order q N),
      mesh N ^2 * ∑ i,|centerAt b u i| ≤ C * (1 + (box (order q N) d 0 0 b).q u) := by
  obtain ⟨C,hC,h⟩ := mass_coercive (q:=q) hd b
  refine ⟨(2*q.radius+1)^2+C, by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with N hn hN u
  have hc := hn u
  have hq : 0 ≤ (box (order q N) d 0 0 b).q u := by
    rw [cost_decomp]
    exact mul_nonneg (by unfold stiffness; positivity)
      (add_nonneg (rim_nonneg _ _) (grad_nonneg _))
  have hi (x : ℝ) : |x| ≤ 1+x^2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun i _ => hi (centerAt b u i))) (sq_nonneg _)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,site_card,nsmul_eq_mul,mul_one,Nat.cast_pow,mul_add]
  have h₁ := pow_le_pow_left₀ (show 0 ≤ (order q N:ℝ)*mesh N by unfold mesh; positivity)
    (mesh_len q hN).2 2
  nlinarith only [h₁,hc,hC,mul_nonneg (sq_nonneg (2*q.radius+1)) hq]

end Debye.Grid
#print axioms Debye.Grid.mass_coercive
#print axioms Debye.Grid.mass_abs
