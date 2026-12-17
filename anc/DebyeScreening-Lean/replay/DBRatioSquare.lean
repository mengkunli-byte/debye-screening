import DBRatioShell
open Finset
noncomputable section
namespace Debye.Grid
open Poisson
variable (Q q : Square) {j : ℕ}

def depth (s : Fin j) : ℕ := ⌊patchRadius q s * (j:ℝ)⌋₊

lemma depth_size (s : Fin j) : j + 1 ≤ depth q s ∧
    (depth q s : ℝ) ≤ (q.radius+3)*j := by
  have hr := q.pos
  have hj : (1:ℝ) ≤ j := by exact_mod_cast s.pos
  have hk : 0 < patchRadius q s := by unfold patchRadius; positivity
  have hh := mul_nonneg hr.le (Nat.cast_nonneg j : (0:ℝ) ≤ j)
  constructor
  · apply Nat.le_floor
    push_cast
    have hb : q.radius+2 ≤ patchRadius q s := le_add_of_nonneg_right (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg j),hj,hh]
  · exact (Nat.floor_le (show 0 ≤ patchRadius q s * (j:ℝ) by positivity)).trans
      (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (by unfold mesh; positivity)).trans (rim_bound q s))
        (Nat.cast_nonneg j))

lemma axis_margin (s : Fin j) (hQ : ‖q.center‖ + q.radius + 10 ≤ Q.clearance)
    (o y : ℝ) (ho : |o| ≤ ‖Q.center‖) (hy : |y| ≤ ‖q.center‖) :
    (depth q s : ℤ) ≤ snap Q j o y ∧ snap Q j o y + (depth q s : ℤ) ≤ order Q j := by
  unfold Square.clearance at hQ
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast s.pos
  have hj : 0 < (j:ℝ) := by linarith
  have hn : 2*Q.radius*j - 1 < (order Q j : ℝ) := by
    unfold order; push_cast
    linarith only [Nat.lt_floor_add_one (Q.radius * j)]
  have h2 : (snap Q j o y : ℝ) ≤ (y-o)*j + (order Q j:ℝ)/2 - 1/2 := Int.floor_le _
  have h3 : (y-o)*j + (order Q j:ℝ)/2 - 1/2 < (snap Q j o y : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have h4 := (depth_size q s).2
  constructor
  · have ht : q.radius+10 ≤ Q.radius+(y-o) := by
      linarith only [hQ,(abs_le.mp hy).1,(abs_le.mp ho).2]
    have hu : (depth q s:ℝ) ≤ snap Q j o y := by
      linarith only [h1,hn,h3,h4,mul_le_mul_of_nonneg_right ht hj.le]
    exact_mod_cast hu
  have ht : q.radius+10 ≤ Q.radius-(y-o) := by
    linarith only [hQ,(abs_le.mp hy).2,(abs_le.mp ho).1]
  have hu : (snap Q j o y:ℝ)+depth q s ≤ order Q j := by
    linarith only [h1,hn,h2,h4,mul_le_mul_of_nonneg_right ht hj.le]
  exact_mod_cast hu

lemma exact_inner (s : Fin j) (i : Site (order Q j)) :
    inner Q q s i ↔ (1 + max |(i.1.val:ℤ)-(mid Q q j).1|
      |(i.2.val:ℤ)-(mid Q q j).2| : ℤ) ≤ depth q s := by
  let t : ℤ := 1 + max |(i.1.val:ℤ)-(mid Q q j).1| |(i.2.val:ℤ)-(mid Q q j).2|
  have ht : 0 ≤ t := by unfold t; positivity
  have hh : (t:ℝ) = 1 + Poisson.dist (node i) (mid Q q j) := by
    simp [Poisson.dist,node,t]
  have hp : 0 < (j:ℝ) := by exact_mod_cast s.pos
  rw [inner,level,mesh,←hh,←div_eq_mul_inv,div_le_iff₀ hp]
  have he : (t:ℝ) = (t.toNat:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg ht).symm
  rw [he]
  have hR : 0 ≤ patchRadius q s * j := by
    have := q.pos; unfold patchRadius; positivity
  rw [← Nat.le_floor_iff hR]
  change t.toNat ≤ depth q s ↔ t ≤ depth q s
  omega

def edgeLen (s : Fin j) : ℕ := 2 * depth q s - 1

lemma in_box (s : Fin j) (hQ : ‖q.center‖ + q.radius + 10 ≤ Q.clearance) :
    ∃ P : SquareBlock (order Q j) (edgeLen q s), ∀ i, inner Q q s i ↔ i ∈ P.points := by
  let u := (mid Q q j).1
  let v := (mid Q q j).2
  let t := depth q s
  let n := order Q j
  have hx : (t:ℤ) ≤ u ∧ u + (t:ℤ) ≤ n :=
    axis_margin Q q s hQ _ _ (le_max_left _ _) (le_max_left _ _)
  have hy : (t:ℤ) ≤ v ∧ v + (t:ℤ) ≤ n :=
    axis_margin Q q s hQ _ _ (le_max_right _ _) (le_max_right _ _)
  have hr : j+1 ≤ t := (depth_size q s).1
  have hk : edgeLen q s = 2*t-1 := rfl
  let P : SquareBlock n (edgeLen q s) :=
    ⟨((u-t+1).toNat,(v-t+1).toNat),by dsimp; omega,by dsimp; omega⟩
  refine ⟨P,fun i => ?_⟩
  rw [exact_inner,P.inside]
  change (1 + max |(i.1.val:ℤ)-u| |(i.2.val:ℤ)-v| : ℤ) ≤ t ↔
    (u-t+1).toNat ≤ i.1.val ∧ i.1.val < (u-t+1).toNat + edgeLen q s ∧
    (v-t+1).toNat ≤ i.2.val ∧ i.2.val < (v-t+1).toNat + edgeLen q s
  rw [← le_sub_iff_add_le',max_le_iff,abs_le,abs_le]
  omega

end Debye.Grid
