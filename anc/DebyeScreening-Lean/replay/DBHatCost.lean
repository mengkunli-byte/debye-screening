import DBHatSlope
/-! # Matching row and column prices with the two square-grid actions -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Hat
open Grid Flow

variable {n : ℕ}

lemma edge_split (u : Heights n) :
    (∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, if i.val + 1 = k.val then (u (i,j)-u (k,j))^2 else 0)
    + (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if j.val + 1 = k.val then (u (i,j)-u (i,k))^2 else 0)
      = Shell.grad u := by
  rw [← Flow.edge_price]
  congr 1
  · rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    simp only [Flow.is_west,← Fin.ext_iff,ite_and]
    by_cases h : i.val+1=k.val <;> simp [h]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun k _ => ?_
    simp only [Flow.is_south,← Fin.ext_iff,ite_and]
    by_cases h : j.val+1=k.val <;> simp [h]

lemma ends_split (u : Heights n) :
    (∑ j, ∑ i, ends i * u (i,j)^2) + (∑ i, ∑ j, ends j * u (i,j)^2) =
      ∑ z, (groundedEnds z:ℝ) * u z ^ 2 := by
  rw [sum_comm,← sum_add_distrib,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [ends,groundedEnds,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  ring

lemma price_split (b : Wall) (d : ℝ) (u : Heights n) :
    (box n d 0 0 b).q u = stiffness d *
      ((∑ j, cost b (fun i => u (i,j))) + (∑ i, cost b (fun j => u (i,j)))) := by
  simp only [cost,sum_add_distrib,← mul_sum]
  rw [add_add_add_comm,edge_split,← mul_add,ends_split,RealBox.q]
  by_cases h : b = .D
  · simp only [box,extra,ite_eq_left h,zero_add,one_mul,mul_add,Shell.grad,
      Shell.diffCost,mul_assoc,mul_sum]
    exact add_comm _ _
  · simp only [box,extra,ite_eq_right h,zero_add,zero_mul,sum_const_zero,
      Shell.grad,Shell.diffCost,add_zero,mul_sum]

end Debye.Hat
