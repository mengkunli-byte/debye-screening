import DBRatioRadius
import DBRatioTrialMass
/-! Disjoint logarithmic test functions respecting every old and new slit. -/

open Finset Real
noncomputable section
namespace Debye.Slits
open Grid Onsager Shell
variable {n k : ℕ} {q : ℝ}

variable (L : Finset (Fin n))
def cape (s : Fin k → Bool) (x : Fin k → Site n) (y : Site n) :=
  ∑ i, Grid.charge (s i) * trial (rad L x i) (x i) y

lemma center (s : Fin k → Bool) (x : Fin k → Site n) (i : Fin k) :
    cape L s x (x i) = Grid.charge (s i) * Real.log (rad L x i) := by
  rw [cape,sum_eq_single_of_mem i (mem_univ _),trial_diag (rad_pos L _ _)]
  intro j _ hji
  rw [(show trial (rad L x j) (x j) (x i) = 0 from by
    by_contra hn;exact rad_support L x j hn (no_offdiag x hji)),mul_zero]

lemma wall_zero (s : Fin k → Bool) (x : Fin k → Site n)
    {y : Site n} (hy : groundedEnds y ≠ 0) : cape L s x y = 0 := by
  exact sum_eq_zero fun i _ => by rw [(show trial (rad L x i) (x i) y = 0 from by
    by_contra hn;exact rad_support L x _ hn (on_wall x _ hy)),mul_zero]

lemma sparse {e : Site n × Site n} (he : e ∈ bonds n)
    (s : Fin k → Bool) (x : Fin k → Site n) :
    diffCost (cape L s x) e = ∑ i, diffCost (trial (rad L x i) (x i)) e := by
  let F (i : Fin k) := Grid.charge (s i) *
    (trial (rad L x i) (x i) e.1 - trial (rad L x i) (x i) e.2)
  have hs (i : Fin k) (hi : F i ≠ 0) :
      ∃ y ∈ ({e.1,e.2} : Finset (Site n)), trial (rad L x i) (x i) y ≠ 0 := by
    by_cases hh : trial (rad L x i) (x i) e.1 = 0
    · refine ⟨e.2,by simp, fun hw => hi ?_⟩
      simp [F,hh,hw]
    · exact ⟨e.1,by simp,hh⟩
  have h (i j : Fin k) (hi : F i ≠ 0) (hj : F j ≠ 0) : i = j := by
    obtain ⟨y,hy,hi⟩ := hs i hi
    obtain ⟨z,hz,hj⟩ := hs j hj
    simp only [mem_insert,mem_singleton] at hy hz
    by_contra hn
    have ht := separated x hn (rad_support L x _ hi) (rad_support L x _ hj)
    have hr (u : Site n) : radius u u = 0 := by simp [radius,xgap,ygap]
    rcases hy with rfl|rfl <;> rcases hz with rfl|rfl
    · rw [hr] at ht; omega
    · exact (short_bond he).not_gt ht
    · rw [rad_symm] at ht; exact (short_bond he).not_gt ht
    · rw [hr] at ht; omega
  rw [diffCost,cape,cape,← sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [square_sum_sparse F h]
  apply sum_congr rfl
  intro i _
  simp only [F,mul_pow,charge_sq,one_mul,diffCost]

def breadth (x : Fin k → Site n) : ℝ := ∑ i, Real.log (rad L x i)

lemma grad_cap (s : Fin k → Bool) (x : Fin k → Site n) :
    grad (cape L s x) ≤ 2*π*breadth L x + 7000*k := by
  rw [grad,sum_congr rfl (fun e he => sparse L he s x),sum_comm]
  have H := sum_le_sum (s := univ) (fun i _ => energy_estimate (rad_pos L x i) (x i))
  simpa only [breadth,grad,sum_add_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_comm (k:ℝ) 7000] using H


lemma line_zero (s : Fin k → Bool) (x : Fin k → Site n) {y : Site n}
    (hy : y.1 ∈ L ∨ y.2 ∈ L) : cape L s x y = 0 :=
  sum_eq_zero fun i _ => by rw [vanishes L x i hy,mul_zero]

lemma mass_cap (s : Fin k → Bool) (x : Fin k → Site n) :
    (∑ y,cape L s x y ^2) ≤ 128 * (n:ℝ)^2 * k := by
  have hs (y : Site n) :
      cape L s x y ^2 = ∑ i,trial (rad L x i) (x i) y ^2 := by
    unfold cape
    rw [square_sum_sparse]
    · simp only [mul_pow,charge_sq,one_mul]
    intro i j hi hj
    by_contra hh
    have he := separated x hh
      (rad_support L x i (right_ne_zero_of_mul hi))
      (rad_support L x j (right_ne_zero_of_mul hj))
    simp [radius,xgap,ygap] at he
  simp_rw [hs]
  rw [sum_comm]
  have ht := sum_le_sum (s:=univ) (fun i _ => trial_sq_sum (rad_pos L x i) (rad_le L x i) (x i))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (k:ℝ)] using ht

end Debye.Slits
