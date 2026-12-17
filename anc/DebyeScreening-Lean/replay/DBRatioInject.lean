import DBRatioLap
import DBRatioScale

/-! Pullback of D-grid precision to an arbitrary square of the lattice.
Includes squares touching or coinciding with the outer grid. -/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Grid.SquareBlock
open Poisson

variable {n k : ℕ} (P : SquareBlock n k) {d : ℝ}

def corner : Point := ((P.lo.1:ℤ),(P.lo.2:ℤ))

lemma node_put (i : Site k) : node (P.put i) = node i + P.corner := by
  change ((((P.lo.1+i.1.val : ℕ):ℤ), ((P.lo.2+i.2.val : ℕ):ℤ)) : Point) = _
  simp [node,corner,add_comm]

def inject : Heights k →ₗ[ℝ] Heights n where
  toFun x i := zeroExt x (node i-P.corner)
  map_add' x y := by
    ext i
    simp [zeroExt,ite_add_zero,← sum_add_distrib]
  map_smul' r x := by
    ext i
    simp [zeroExt,mul_sum,mul_ite]

@[simp] lemma inject_put (x : Heights k) (i : Site k) :
    P.inject x (P.put i) = x i := by
  change zeroExt x (node (P.put i)-P.corner) = _
  rw [node_put,add_sub_cancel_right,zeroExt_node]

lemma inject_out (x : Heights k) (i : Site n) (h : i ∉ P.points) :
    P.inject x i = 0 := by
  apply zeroExt_out
  intro j he
  have hj := node_inj ((P.node_put j).trans (sub_eq_iff_eq_add.mp he).symm)
  exact h (mem_map.mpr ⟨j,mem_univ _,hj⟩)

lemma zeroExt_inject (x : Heights k) (p : Point) :
    zeroExt (P.inject x) p = zeroExt x (p-P.corner) := by
  rw [zeroExt,← P.restrict_sum (fun i => if p = node i then P.inject x i else 0)
    (fun i h => by simp [P.inject_out x i h])]
  simp only [inject_put,zeroExt,node_put,sub_eq_iff_eq_add]

lemma lap_inject (x : Heights k) (i : Site k) :
    lap (zeroExt (P.inject x)) (node (P.put i)) = lap (zeroExt x) (node i) := by
  simp only [lap,four,node_put,zeroExt_inject,add_sub_cancel_right,
    Prod.fst_add,Prod.snd_add]
  congr 5 <;> apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> ring

lemma polar_inject (d A A' : ℝ) (x y : Heights k) :
    (box n d A 0 .D).polar (P.inject x) (P.inject y) =
      (box k d A' 0 .D).polar x y := by
  rw [polar_lap,polar_lap,← P.restrict_sum
    (fun i => lap (zeroExt (P.inject x)) (node i) * P.inject y i)
    (fun i hi => by rw [inject_out _ _ i hi,mul_zero])]
  simp only [lap_inject,inject_put]

lemma q_inject (d A A' : ℝ) (x : Heights k) :
    (box n d A 0 .D).q (P.inject x) = (box k d A' 0 .D).q x := by
  rw [← RealBox.polar_diag,← RealBox.polar_diag,P.polar_inject d A A']

end Debye.Grid.SquareBlock
