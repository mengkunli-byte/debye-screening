import DBRatioEnvelope
import DBRatioResponse

/-! Round the centre, not the two faces independently. Every moving patch
is then an exact lattice square. The lost collar is at most two mesh sizes. -/
open Finset
noncomputable section
namespace Debye.Grid
open Poisson

variable (Q q : Square) {j : ℕ}

def distCell (j : ℕ) (i : Site (order Q j)) :=
  ‖location Q.center (mesh j) i - q.center‖

def snap (j : ℕ) (o y : ℝ) : ℤ :=
  ⌊(y-o)*(j:ℝ)+(order Q j:ℝ)/2-1/2⌋

def mid (j : ℕ) : Point :=
  (snap Q j Q.center.1 q.center.1,snap Q j Q.center.2 q.center.2)

def level (j : ℕ) (i : Site (order Q j)) :=
  (1 + Poisson.dist (node i) (mid Q q j)) * mesh j

lemma snap_margin (hj : 0 < j) (o y : ℝ) (i : ℕ) :
    |loc1 Q j o i - y| ≤ (1 + |(i:ℝ)-snap Q j o y|) * mesh j ∧
    (1 + |(i:ℝ)-snap Q j o y|) * mesh j ≤ |loc1 Q j o i - y| + 2 * mesh j := by
  let r := (y-o)*(j:ℝ)+(order Q j:ℝ)/2-1/2
  have hf : (snap Q j o y : ℝ) ≤ r := Int.floor_le r
  have hg : r < (snap Q j o y : ℝ)+1 := Int.lt_floor_add_one r
  have hJ : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hw : (loc1 Q j o i - y)*j = (i:ℝ) - r := by
    unfold loc1 r mesh
    field_simp
    ring
  rw [mesh,←div_eq_mul_inv,le_div_iff₀ hJ,
    show |loc1 Q j o i - y| * j = |(i:ℝ)-r| by rw [←hw,abs_mul,abs_of_pos hJ]]
  rw [div_le_iff₀ hJ,add_mul,mul_assoc,inv_mul_cancel₀ hJ.ne',mul_one,
    show |loc1 Q j o i - y| * j = |(i:ℝ)-r| by rw [←hw,abs_mul,abs_of_pos hJ]]
  constructor
  · apply abs_le.mpr
    constructor <;> linarith only [hf,hg,le_abs_self ((i:ℝ)-snap Q j o y),
      neg_le_abs ((i:ℝ)-snap Q j o y)]
  rw [← le_sub_iff_add_le',abs_le]
  constructor <;> linarith only [hf,hg,le_abs_self ((i:ℝ)-r),neg_le_abs ((i:ℝ)-r)]

lemma level_margin (hj : 0 < j) (i : Site (order Q j)) :
    distCell Q q j i ≤ level Q q j i ∧
    level Q q j i ≤ distCell Q q j i + 2*mesh j := by
  have h1 := snap_margin Q hj Q.center.1 q.center.1 i.1
  have h2 := snap_margin Q hj Q.center.2 q.center.2 i.2
  unfold level Poisson.dist node mid
  simp only [Int.cast_natCast]
  rw [add_max, max_mul_of_nonneg _ _ (show 0 ≤ mesh j by unfold mesh; positivity)]
  exact ⟨max_le_max h1.1 h2.1,(max_le_max h1.2 h2.2).trans_eq (max_add_add_right _ _ _)⟩

lemma Poisson.tri (u v w : Point) :
    Poisson.dist u w ≤ Poisson.dist u v + Poisson.dist v w := by
  rw [Poisson.dist,Poisson.dist,Poisson.dist]
  exact max_le ((abs_sub_le _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((abs_sub_le _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem level_le (i p : Site (order Q j)) :
    level Q q j p ≤ level Q q j i + Poisson.dist (node p) (node i) * mesh j := by
  rw [level,level,←add_mul,add_assoc]
  exact mul_le_mul_of_nonneg_right (add_le_add_right
    ((Poisson.tri _ (node i) _).trans_eq (add_comm _ _)) _) (by unfold mesh; positivity)

end Debye.Grid
