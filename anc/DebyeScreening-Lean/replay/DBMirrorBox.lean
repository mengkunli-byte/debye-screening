import DBMirror

/-! Reflection symmetry and the square-root factorization hold directly
for the finite-volume Lebesgue Gibbs density, prior to normalization. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid
variable {m n : ℕ}

def flipBond (e : Site n × Site n) : Site n × Site n :=
  if e.1.1 = e.2.1 then (rev e.2,rev e.1) else (rev e.1,rev e.2)

@[simp] theorem flip_twice (e : Site n × Site n) : flipBond (flipBond e) = e := by
  obtain ⟨i,j⟩ := e
  by_cases h : i.1 = j.1
  · simp [flipBond,h,rev]
    exact Prod.ext h.symm rfl
  · simp [flipBond,h,rev]

theorem flip_bond_mem {e : Site n × Site n} (he : e ∈ bonds n) : flipBond e ∈ bonds n := by
  obtain ⟨i,j⟩ := e
  rw [mem_bonds] at he ⊢
  simp only [step] at he
  by_cases h : i.1 = j.1
  · rw [flipBond, ite_eq_left h]
    right
    simp only [rev,Fin.val_rev]
    rcases he with he|he <;> omega
  · rw [flipBond, ite_eq_right h]
    left
    simp only [rev,Fin.val_rev]
    rcases he with he|he <;> omega

theorem ends_rev (i : Site n) : groundedEnds (rev i) = groundedEnds i := by
  have a : (rev i).2.val = 0 ↔ i.2.val + 1 = n := by rw [rev_ht]; omega
  have b : (rev i).2.val + 1 = n ↔ i.2.val = 0 := by rw [rev_ht]; omega
  simp only [groundedEnds, a, b, show (rev i).1 = i.1 from rfl]; omega

theorem weight_rev (d A t : ℝ) (b : Wall) (h : Heights n) :
    (box n d A t b).weight (h ∘ rev) = (box n d A t b).weight h := by
  let B := box n d A t b
  have phase : B.phaseSum (h ∘ rev) = B.phaseSum h :=
    Equiv.sum_comp (symm n) (fun i => A * Real.cos (h i))
  have mass : ∑ i, B.mass i * ((h ∘ rev) i)^2 = ∑ i, B.mass i * (h i)^2 := by
    refine Eq.trans ?_ (Equiv.sum_comp (symm n) (fun i => B.mass i * (h i)^2))
    apply sum_congr rfl
    intro i _
    simp [B,box,symm,ends_rev]
  have bd : ∑ e ∈ B.bonds, B.K * ((h ∘ rev) e.1 - (h ∘ rev) e.2)^2 =
      ∑ e ∈ B.bonds, B.K * (h e.1 - h e.2)^2 := by
    refine sum_bij' (fun e _ => flipBond e) (fun e _ => flipBond e)
      (fun _ he => flip_bond_mem he) (fun _ he => flip_bond_mem he)
      (fun e _ => flip_twice e) (fun e _ => flip_twice e) ?_
    intro e _
    simp only [flipBond,Function.comp_apply]
    split <;> ring
  change B.weight _ = B.weight _
  rw [RealBox.weight, RealBox.weight, phase,RealBox.q, RealBox.q,mass,bd]

lemma side {i j : Site (2*m+1)} (h : step i j) :
    (m ≤ i.2.val ∧ m ≤ j.2.val) ∨ (i.2.val ≤ m ∧ j.2.val ≤ m) := by
  rcases h with h|h <;> omega

lemma patch_site (x : Seam m) (y z : Half m) (i : Site (2*m+1)) (F : ℝ → ℝ) :
    F (pack m (x,y,z) i) + F (pack m (x,0,0) i) =
      F (pack m (x,y,0) i) + F (pack m (x,0,z) i) := by
  rcases le_total m i.2.val with h|h
  · rw [pack_hi h x y z 0,pack_hi h x 0 z 0]
  · rw [pack_lo h x y z 0,pack_lo h x y 0 0,add_comm]

lemma patch_bond (x : Seam m) (y z : Half m) {i j : Site (2*m+1)} (h : step i j)
    (F : ℝ → ℝ → ℝ) :
    F (pack m (x,y,z) i) (pack m (x,y,z) j) + F (pack m (x,0,0) i) (pack m (x,0,0) j) =
      F (pack m (x,y,0) i) (pack m (x,y,0) j) + F (pack m (x,0,z) i) (pack m (x,0,z) j) := by
  rcases side h with ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [pack_hi hi x y z 0,pack_hi hj x y z 0,pack_hi hi x 0 z 0,pack_hi hj x 0 z 0]
  · rw [pack_lo hi x y z 0,pack_lo hj x y z 0,pack_lo hi x y 0 0,pack_lo hj x y 0 0,add_comm]

theorem weight_split (d A t : ℝ) (b : Wall) (x : Seam m) (y z : Half m) :
    let B := box (2*m+1) d A t b
    B.weight (pack m (x,y,z)) * B.weight (pack m (x,0,0)) =
      B.weight (pack m (x,y,0)) * B.weight (pack m (x,z,0)) := by
  intro B
  have hswap : B.weight (pack m (x,z,0)) = B.weight (pack m (x,0,z)) := by
    rw [pack_swap,weight_rev]
  rw [hswap]
  have hp : B.phaseSum (pack m (x,y,z)) + B.phaseSum (pack m (x,0,0)) =
      B.phaseSum (pack m (x,y,0)) + B.phaseSum (pack m (x,0,z)) := by
    unfold RealBox.phaseSum
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => patch_site x y z i (fun u => B.activity i * Real.cos u)
  have hq : B.q (pack m (x,y,z)) + B.q (pack m (x,0,0)) =
      B.q (pack m (x,y,0)) + B.q (pack m (x,0,z)) := by
    unfold RealBox.q
    rw [add_add_add_comm,add_add_add_comm (∑ i, B.mass i * (pack m (x,y,0) i)^2)]
    congr 1
    · rw [← sum_add_distrib,← sum_add_distrib]
      exact sum_congr rfl fun i _ => patch_site x y z i (fun u => B.mass i * u^2)
    · rw [← sum_add_distrib,← sum_add_distrib]
      exact sum_congr rfl fun e he => patch_bond x y z ((mem_bonds e).mp he)
        (fun u v => B.K * (u-v)^2)
  unfold RealBox.weight
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  linarith only [hp,hq]

end Debye.Grid
