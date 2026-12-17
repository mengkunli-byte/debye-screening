import DBOnSpace

/-! # Multipoint variational lower bounds

A combined trial function is exactly a sum of disjoint one-point
capacitors. The factor 2d is the optimizer for stiffness 1/(4πd).
No assumption on collisions among the sites is made. -/
open Finset Real
noncomputable section
namespace Debye.Shell
open Grid
variable {k n : ℕ}

theorem square_sum_sparse {I : Type*} [Fintype I] (f : I → ℝ)
    (h : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) :
    (∑ i, f i)^2 = ∑ i, (f i)^2 := by
  classical
  rw [sq,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hi : f i = 0
  · simp [hi]
  · have hf (j : I) (hj : j ∈ univ) (hne : j ≠ i) : f j = 0 :=
      Classical.byContradiction fun hh => hne (h _ _ hh hi)
    rw [sum_eq_single_of_mem i (mem_univ _) hf,sq]

lemma charge_sq (b : Bool) : (Grid.charge b)^2 = 1 := by
  cases b <;> norm_num [Grid.charge]

def together (s : Fin k → Bool) (x : Fin k → Site n) (y : Site n) :=
  ∑ i, Grid.charge (s i) * trial (safe x i) (x i) y

lemma value_at (s : Fin k → Bool) (x : Fin k → Site n) (i : Fin k) :
    together s x (x i) = Grid.charge (s i) * Real.log (safe x i) := by
  rw [together,sum_eq_single_of_mem i (mem_univ _),trial_diag (safe_pos _ _)]
  intro j _ hji
  rw [no_offdiag x hji,mul_zero]

lemma value_wall (s : Fin k → Bool) (x : Fin k → Site n)
    {y : Site n} (hy : groundedEnds y ≠ 0) : together s x y = 0 := by
  exact sum_eq_zero fun _ _ => by rw [on_wall x _ hy,mul_zero]

lemma short_bond {e : Site n × Site n} (he : e ∈ bonds n) : radius e.1 e.2 ≤ 1 := by
  unfold radius xgap ygap Nat.dist
  rcases (mem_bonds e).mp he with h|h <;> omega

lemma diffuse {e : Site n × Site n} (he : e ∈ bonds n)
    (s : Fin k → Bool) (x : Fin k → Site n) :
    diffCost (together s x) e = ∑ i, diffCost (trial (safe x i) (x i)) e := by
  let F (i : Fin k) := Grid.charge (s i) *
    (trial (safe x i) (x i) e.1 - trial (safe x i) (x i) e.2)
  have hs (i : Fin k) (hi : F i ≠ 0) :
      ∃ y ∈ ({e.1,e.2} : Finset (Site n)), trial (safe x i) (x i) y ≠ 0 := by
    by_cases hh : trial (safe x i) (x i) e.1 = 0
    · refine ⟨e.2,by simp, fun hw => hi ?_⟩
      simp [F,hh,hw]
    · exact ⟨e.1,by simp,hh⟩
  have h (i j : Fin k) (hi : F i ≠ 0) (hj : F j ≠ 0) : i = j := by
    obtain ⟨y,hy,hi⟩ := hs i hi
    obtain ⟨z,hz,hj⟩ := hs j hj
    simp only [mem_insert,mem_singleton] at hy hz
    by_contra hn
    have ht := separated x hn hi hj
    have hr (u : Site n) : radius u u = 0 := by simp [radius,xgap,ygap]
    rcases hy with rfl|rfl <;> rcases hz with rfl|rfl
    · rw [hr] at ht; omega
    · exact (short_bond he).not_gt ht
    · rw [rad_symm] at ht; exact (short_bond he).not_gt ht
    · rw [hr] at ht; omega
  rw [diffCost,together,together,← sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [square_sum_sparse F h]
  apply sum_congr rfl
  intro i _
  simp only [F,mul_pow,charge_sq,one_mul,diffCost]

def lengthSum (x : Fin k → Site n) : ℝ := ∑ i, Real.log (safe x i)

lemma total_gradient (s : Fin k → Bool) (x : Fin k → Site n) :
    grad (together s x) ≤ 2*π*lengthSum x + 7000*k := by
  rw [grad,sum_congr rfl (fun e he => diffuse he s x),sum_comm]
  have H := sum_le_sum (s := univ) (fun i _ => energy_estimate (safe_pos x i) (x i))
  simpa only [lengthSum,grad,sum_add_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_comm (k:ℝ) 7000] using H

lemma total_q (s : Fin k → Bool) (x : Fin k → Site n)
    (d : ℝ) (b : Wall) :
    (box n d 0 0 b).q (together s x) = stiffness d * grad (together s x) := by
  rw [RealBox.q]
  have hr (y : Site n) (_ : y ∈ univ) :
      (box n d 0 0 b).mass y * (together s x y)^2 = 0 := by
    by_cases hw : groundedEnds y = 0
    · simp [box,hw]
    · simp [value_wall s x hw]
  rw [sum_eq_zero hr,zero_add,grad,mul_sum]
  rfl

lemma array_ev (s : Fin k → Bool) (x : Fin k → Site n) (o : Plane) (a : ℝ) :
    (∑ y, arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s x y * together s x y) =
    lengthSum x := by
  rw [source_read,univ_eq_empty,sum_empty,zero_add]
  apply sum_congr rfl
  intro i _
  rw [value_at,← mul_assoc,← sq,charge_sq,one_mul]

/-- Error in the *half* variance. -/
def margin (d : ℝ) := (2*d)^2 * stiffness d * 7000/2

lemma variational (s : Fin k → Bool) (x : Fin k → Site n) (o : Plane) (a d : ℝ)
    (hd : 0 < d) (b : Wall) :
    2*(d*lengthSum x - margin d * k) ≤
      2*(∑ y, arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s x y *
          (((2*d) • together s x) y)) -
      (box n d 0 0 b).q ((2*d) • together s x) := by
  have hh := mul_le_mul_of_nonneg_left (total_gradient s x)
    (by unfold stiffness; positivity : 0 ≤ (2*d)^2 * stiffness d)
  have hs : (2*d)^2 * stiffness d * (2*π) = 2*d := by
    unfold stiffness
    have hp := Real.pi_pos
    field_simp
    ring
  rw [mul_add] at hh
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm
    (arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s x _) (2*d)]
  rw [← mul_sum,array_ev,RealBox.q_smul,total_q]
  rw [← mul_assoc _ (2*π),hs] at hh
  unfold margin
  linarith

theorem grounded_variance (s : Fin k → Bool) (x : Fin k → Site n)
    (o : Plane) (a d : ℝ) (hd : 0 < d) :
    2*(d*lengthSum x - margin d*k) ≤
      (box n d 0 0 .D).dualVar (RealBox.source
        (arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s x)) := by
  refine (variational s x o a d hd .D).trans ?_
  apply ((box n d 0 0 .D).dualVar_isLUB (grounded n _ _ _ .D hd le_rfl (Or.inl rfl)) _).1
  exact ⟨(2*d) • together s x,by rw [RealBox.source_apply]⟩
end Debye.Shell
