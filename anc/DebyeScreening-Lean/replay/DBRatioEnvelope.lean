import DBRatioScale
import DBPatch
open Filter Finset
noncomputable section
namespace Debye.Grid

/-- Discrete envelope of a fixed square enlarged by three.  One more
unit is available for mesh rounding in the path comparison. -/
def tube (q : Square) (j : ℕ) := ⌊2*(q.radius+3)*(j:ℝ)⌋₊ + 3

variable {j : ℕ} (Q q : Square)

lemma tube_size (hj : 4 ≤ j) : j ≤ tube q j ∧
    (tube q j : ℝ) ≤ (2*q.radius+9)*j := by
  have hr := q.pos
  have ht : (4:ℝ) ≤ j := by exact_mod_cast hj
  have hlo := Nat.lt_floor_add_one (2*(q.radius+3)*(j:ℝ))
  have hhi := Nat.floor_le (by positivity : 0 ≤ 2*(q.radius+3)*(j:ℝ))
  have hm : (j:ℝ) ≤ tube q j := by
    unfold tube
    push_cast
    nlinarith only [hlo,ht, mul_nonneg hr.le (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  refine ⟨by exact_mod_cast hm,?_⟩
  unfold tube
  push_cast
  linarith only [hhi,ht]

def loc1 (j : ℕ) (o : ℝ) (i : ℕ) :=
  o + ((i:ℝ)+1/2 - (order Q j:ℝ)/2) * mesh j

theorem envelope_axis (hj : 4 ≤ j)
    (hQ : ‖q.center‖ + q.radius + 10 ≤ Q.clearance)
    (o y : ℝ) (ho : |o| ≤ ‖Q.center‖) (hy : |y| ≤ ‖q.center‖) :
    ∃ s : ℕ, s + tube q j ≤ order Q j ∧
      ∀ i : ℕ, (|loc1 Q j o i - y| ≤ q.radius+3 → s ≤ i ∧ i < s+tube q j) ∧
        (s ≤ i → i < s+tube q j → |loc1 Q j o i - y| ≤ q.radius+4) := by
  unfold Square.clearance at hQ
  have ht : (4:ℝ) ≤ j := by exact_mod_cast hj
  have hJ : 0 < (j:ℝ) := by linarith
  have hn : 2 * Q.radius * j - 1 < (order Q j : ℝ) := by
    unfold order
    push_cast
    linarith only [Nat.lt_floor_add_one (Q.radius * j)]
  let u := (y-o-(q.radius+3)) * (j:ℝ) + (order Q j:ℝ)/2 - 1/2
  have hu : 0 ≤ u := by
    have he : 7 ≤ Q.radius + (y-o-(q.radius+3)) := by
      linarith [(abs_le.mp ho).2,(abs_le.mp hy).1]
    unfold u
    linarith only [mul_le_mul_of_nonneg_right he hJ.le,ht,hn]
  have hf := Nat.floor_le hu
  have hg := Nat.lt_floor_add_one u
  have hk := Nat.floor_le (show 0 ≤ 2*(q.radius+3)*(j:ℝ) from
    mul_nonneg (mul_nonneg zero_le_two (by linarith [q.pos])) hJ.le)
  have hl := Nat.lt_floor_add_one (2*(q.radius+3)*(j:ℝ))
  refine ⟨⌊u⌋₊,?_,fun i => ?_⟩
  · have he : 7 ≤ Q.radius - (y-o+(q.radius+3)) := by
      linarith [(abs_le.mp ho).1,(abs_le.mp hy).2]
    have hh : (⌊u⌋₊:ℝ) + (tube q j:ℝ) ≤ (order Q j : ℝ) := by
      unfold tube
      push_cast
      unfold u at hf
      linarith only [mul_le_mul_of_nonneg_right he hJ.le,hf,hk,ht,hn]
    exact_mod_cast hh
  have he : (loc1 Q j o i - y) * j = (i:ℝ)-u-(q.radius+3)*j := by
    unfold loc1 mesh u
    field_simp
    ring
  constructor
  · intro hi
    have hi' := (mul_le_mul_of_nonneg_right (abs_le.mp hi).1 hJ.le)
    have hi'' := (mul_le_mul_of_nonneg_right (abs_le.mp hi).2 hJ.le)
    have h1 : (⌊u⌋₊:ℝ) ≤ i := by linarith only [hi',he,hf]
    have h2 : (i:ℝ) < (⌊u⌋₊:ℝ) + (tube q j:ℝ) := by
      unfold tube
      push_cast
      linarith only [hi'',he,hg,hl]
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  intro hi hz
  have h1 : (⌊u⌋₊:ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (i:ℝ) < (⌊u⌋₊:ℝ) + (tube q j:ℝ) := by exact_mod_cast hz
  unfold tube at h2
  push_cast at h2
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hJ <;> linarith only [h1,h2,he,hg,hf,hk,ht]

def Encloses (j : ℕ) (P : SquareBlock (order Q j) (tube q j)) :=
  Near Q q j P.vec ∧ ∀ i, ‖location Q.center (mesh j) i - q.center‖ ≤
    q.radius+3 → i ∈ P.points

theorem square_envelope (hj : 4 ≤ j)
    (hQ : ‖q.center‖ + q.radius + 10 ≤ Q.clearance) :
    ∃ P : SquareBlock (order Q j) (tube q j), Encloses Q q j P := by
  obtain ⟨a,ha,hu⟩ := envelope_axis Q q hj hQ Q.center.1 q.center.1
    (le_max_left _ _) (le_max_left _ _)
  obtain ⟨b,hb,hv⟩ := envelope_axis Q q hj hQ Q.center.2 q.center.2
    (le_max_right _ _) (le_max_right _ _)
  let P : SquareBlock (order Q j) (tube q j) := ⟨(a,b),ha,hb⟩
  refine ⟨P,?_,?_⟩
  · intro i hi
    have hh : i ∈ P.points := by
      by_contra he
      exact hi (by simp [SquareBlock.vec,he])
    rw [P.inside] at hh
    exact max_le ((hu i.1).2 hh.1 hh.2.1) ((hv i.2).2 hh.2.2.1 hh.2.2.2)
  intro i hi
  have hx := (hu i.1).1 ((le_max_left _ _).trans hi)
  have hy := (hv i.2).1 ((le_max_right _ _).trans hi)
  rw [P.inside]
  exact ⟨hx.1,hx.2,hy.1,hy.2⟩

end Debye.Grid
