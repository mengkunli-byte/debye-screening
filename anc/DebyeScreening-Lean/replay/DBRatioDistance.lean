import DBRatioShield
import DBSubFocus
/-! Chebyshev radial geometry for the family of nested pin patches. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}


def rangeOf (c i : Site n) := max (Nat.dist c.1.val i.1.val) (Nat.dist c.2.val i.2.val)

lemma range_le : rangeOf c i ≤ R ↔
    c.1.val ≤ i.1.val+R ∧ i.1.val ≤ c.1.val+R ∧
    c.2.val ≤ i.2.val+R ∧ i.2.val ≤ c.2.val+R := by
  simp only [rangeOf,Nat.dist,max_le_iff]; omega

lemma range_poisson (c i : Site n) : (rangeOf c i : ℝ) = Poisson.dist (node c) (node i) := by
  simp only [rangeOf,Nat.cast_max,cast_dist,Poisson.dist,node,Int.cast_natCast]

lemma close_step (c : Site n) (h : step i j) :
    rangeOf c i ≤ rangeOf c j + 1 ∧ rangeOf c j ≤ rangeOf c i + 1 := by
  have hi := Poisson.tri (node c) (node i) (node j)
  have hj := Poisson.tri (node c) (node j) (node i)
  rw [dist_sym (node j),step_dist h] at hj
  rw [step_dist h] at hi
  rw [←range_poisson,←range_poisson] at hi hj
  exact ⟨by exact_mod_cast hj,by exact_mod_cast hi⟩

structure RingBox (P : SquareBlock n m) (c : Site n) (R N : ℕ) : Prop where
  x : P.lo.1 + R = c.1.val
  y : P.lo.2 + R = c.2.val
  width : m = 2*R+1
  pos : 0 < N
  small : 3*N ≤ R
  large : R ≤ 4*N
  inner : ∀ i∈P.points,groundedEnds i = 0

namespace RingBox
variable (u : RingBox P c R N)
include u

lemma mem : i ∈ P.points ↔ rangeOf c i ≤ R := by
  rw [P.inside,range_le]
  have hx := u.x
  have hy := u.y
  have hw := u.width
  omega

lemma rim_value (hi : OnRim P.points i) : rangeOf c i = R+1 := by
  obtain ⟨hn,j,hj,he⟩ := hi
  rw [u.mem] at hn hj
  rcases he with h|h
  · have := close_step c h;omega
  · have := close_step c h;omega

lemma diameter : m ≤ 9*N := by
  have := u.pos
  have := u.large
  rw [u.width]
  omega

lemma enclosed {p : Site n} (hp : rangeOf c p ≤ 2*N)
    (x : ℤ) (hx : x ∈ Icc (-(N:ℤ)) N) (y : ℤ) (hy : y ∈ Icc (-(N:ℤ)) N) :
    ∃ i∈P.points,node i=((node p).1+x,(node p).2+y) := by
  simp only [mem_Icc] at hx hy
  rw [range_le] at hp
  have hu := u.small
  have hw := u.width
  have ha := P.xh
  have hb := P.yh
  have h1 := u.x
  have h2 := u.y
  let l := ((p.1.val:ℤ)+x).toNat
  let r := ((p.2.val:ℤ)+y).toNat
  have hl : P.lo.1 ≤ l ∧ l < P.lo.1+m := by unfold l; omega
  have hr : P.lo.2 ≤ r ∧ r < P.lo.2+m := by unfold r; omega
  refine ⟨(⟨l,by omega⟩,⟨r,by omega⟩), (P.inside _).mpr ⟨hl.1,hl.2,hr.1,hr.2⟩,?_⟩
  simp only [node,Prod.mk.injEq,l,r]
  omega

lemma widthBound (i : Site n) (hi : i∈P.points) :
    |(i.1.val:ℝ)-c.1.val| ≤ 4*N := by
  rw [abs_sub_comm,←cast_dist]
  exact_mod_cast (le_max_left _ _).trans ((u.mem.mp hi).trans u.large)

lemma far {p : Site n} (hp : p ∉ P.points) (hi : rangeOf c i ≤ 2*N) :
    (N:ℝ) ≤ 1+Poisson.dist (node i) (node p) := by
  rw [u.mem] at hp
  have hu := u.small
  have h : rangeOf c i + N ≤ rangeOf c p := by omega
  have h' : (rangeOf c i:ℝ) + N ≤ rangeOf c p := by exact_mod_cast h
  rw [range_poisson, range_poisson] at h'
  linarith only [h',Poisson.tri (node c) (node i) (node p)]

end RingBox

end Debye.Slits
