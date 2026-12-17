import DBRatioShieldArrows
import DBRatioSquareLaw
import DBRatioSignOrder

/-! The ON trial functions are admissible in a conditional D-Gaussian
on a patch with arbitrary ground pins along a bounded set of lines. -/

open MeasureTheory Finset Real
noncomputable section
namespace Debye.Slits
open Grid Shell Onsager Pins
variable {n m k : ℕ} {A d t M q a g c : ℝ} {b : Wall}
  {I J H : Finset (Site n)} {P : SquareBlock n m} {L : Finset (Fin m)}


def Covers (P : SquareBlock n m) (L : Finset (Fin m)) (H J : Finset (Site n)) : Prop :=
  ∀ i : Site m, P.put i ∉ J ∨ P.put i ∈ H → i.1 ∈ L ∨ i.2 ∈ L

abbrev sealed (A d t : ℝ) (b : Wall) (H J : Finset (Site n)) :=
  ground (ground (box n d A t b) H) Jᶜ

lemma cover_zero (h : Covers P L H J) (s : Fin k → Bool) (x : Fin k → Site m)
    (i : Site n) (hi : i ∉ J ∨ i ∈ H) : P.inject (cape L s x) i = 0 := by
  by_cases hp : i ∈ P.points
  · obtain ⟨y,_,rfl⟩ := mem_map.mp hp
    rw [P.inject_put]
    exact line_zero L s x (h y hi)
  · exact P.inject_out _ _ hp

lemma clean_q (B : RealBox (Site n)) (x : Heights n) (hx : ∀ i∈H,x i=0) :
    (ground B H).q x = B.q x := by
  rw [q_ground,wipe_zero hx,sum_eq_zero (s:=H) (f:=fun i => x i ^2)
    (fun i hi => by rw [hx i hi]; norm_num)]
  ring

lemma q_le (x : Heights n) (b : Wall) (A t : ℝ) (hd : 0 < d) :
    (box n d A t b).q x ≤
    (box n d 0 0 .D).q x + t * (∑ i, x i ^ 2) := by
  rw [RealBox.q,RealBox.q,add_right_comm _ _ (t * _)]
  apply add_le_add_left
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [box,↓reduceIte,zero_add]
  split
  · exact le_of_eq (by ring)
  · simp
    unfold stiffness; positivity

def tax (d M : ℝ) := (2*d)^2 * (stiffness d * 7000 + 128*M) / 2

lemma q_le_trial (h : Covers P L H J) (s : Fin k → Bool) (x : Fin k → Site m)
    (A : ℝ) (b : Wall) (hd : 0 < d) (ht : 0 ≤ t) (hM : t*m^2 ≤ M) :
    (sealed A d t b H J).q (P.inject (cape L s x)) ≤
      stiffness d * (2*π*breadth L x + 7000*k) + 128*M*k := by
  let y := cape L s x
  rw [sealed,clean_q _ _ (fun i hi => cover_zero h s x i (.inl (mem_compl.mp hi))),
    clean_q _ _ (fun i hi => cover_zero h s x i (.inr hi))]
  apply (q_le _ _ _ _ hd).trans
  rw [P.q_inject _ _ 0,←P.restrict_sum (fun i => P.inject y i ^2)
    (fun i hi => by simp [P.inject_out _ _ hi])]
  simp only [SquareBlock.inject_put]
  apply add_le_add
  · have hr (z : Site m) (_ : z ∈ univ) : (box m d 0 0 .D).mass z * (y z)^2 = 0 := by
      by_cases hw : groundedEnds z = 0
      · simp [box,hw]
      · simp [y,wall_zero L s x hw]
    rw [RealBox.q,sum_eq_zero hr,zero_add]
    have hp := mul_le_mul_of_nonneg_left (grad_cap L s x) (by unfold stiffness; positivity : 0 ≤ stiffness d)
    rw [grad,mul_sum] at hp
    exact hp
  · refine (mul_le_mul_of_nonneg_left (mass_cap L s x) ht).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α:=ℝ) k)]

end Debye.Slits
