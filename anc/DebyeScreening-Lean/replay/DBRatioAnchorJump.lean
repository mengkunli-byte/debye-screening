import DBRatioAnchorTurn

/-! The conditioned harmonic mode, returned mod 2π to its principal
interval, incurs bounded energy even before the first real pin. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins RealBox Shell
open scoped Classical
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}

variable {p : Site n} {I : Finset (Site n)}


def liftRisk (d : ℝ) := 2*(165888 / stiffness d) + 2*Real.pi^2
def liftExpense (d : ℝ) := 162*stiffness d * (liftRisk d + liftRisk d)

def liftedBudget (P : SquareBlock n m) (B : RealBox (Site n)) (i : Site n) (x : Heights n) :=
  2*oscillation P B i x ^ 2 + 2*Real.pi^2

lemma budget_integral (u : RingBox P c R N) (h : Admits (box n d A 0 .N) P.points)
    (p : Site n) (hd : 0<d) (ha : 0≤A) (hi : rangeOf c i ≤ 2*N) :
    Integrable (liftedBudget P (box n d A 0 .N) i) (freeLaw p d A) ∧
    (∫ x,liftedBudget P (box n d A 0 .N) i x ∂freeLaw p d A) ≤ liftRisk d := by
  obtain ⟨hI,hE⟩ := oscillation_risk u h p hd ha hi
  have := freeLaw_prob p hd A
  refine ⟨(hI.const_mul 2).add (integrable_const _),?_⟩
  unfold liftedBudget liftRisk
  rw [integral_add (hI.const_mul 2) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hE (by norm_num)) _

lemma lifted_jump (u : RingBox P c R N) (h : Admits (box n d A 0 .N) P.points)
    (p : Site n) (hd : 0<d) (ha : 0≤A) (hx : ∀ i∈X,rangeOf c i ≤ N) :
    ∃ F : Heights n → ℝ, Integrable F (freeLaw p d A) ∧
      (∀ x, (box n d A 0 .N).q (jump (box n d A 0 .N) P.points X
        (lifted P (box n d A 0 .N) x)) ≤ F x) ∧
      (∫ x,F x ∂freeLaw p d A) ≤ liftExpense d := by
  let B := box n d A 0 .N
  let η := ramp c N
  let g := liftedBudget P B
  let F := fun (e : Site n × Site n) (x : Heights n) =>
    (η e.1 - η e.2)^2 * (g e.1 x + g e.2 x)
  have hc (e) (he : e∈B.bonds) : Integrable (F e) (freeLaw p d A) ∧
      (∫ x,F e x ∂freeLaw p d A) ≤ (η e.1 - η e.2)^2 * (liftRisk d + liftRisk d) := by
    by_cases hn : η e.1 = η e.2
    · simp [F,hn]
    obtain ⟨hi,hj⟩ := active u.pos ((mem_bonds _).mp he) hn
    obtain ⟨hI,hV⟩ := budget_integral u h p hd ha hi
    obtain ⟨hJ,hU⟩ := budget_integral u h p hd ha hj
    refine ⟨(hI.add hJ).const_mul _,?_⟩
    unfold F g B
    rw [integral_const_mul,integral_add hI hJ]
    exact mul_le_mul_of_nonneg_left (add_le_add hV hU) (sq_nonneg _)
  have hi := fun e he => (hc e he).1
  refine ⟨fun x => B.K * (∑ e∈B.bonds,F e x), (integrable_finsetSum _ hi).const_mul _,?_,?_⟩
  · intro x
    apply (jump_dom (X:=X) h _ η u.zero (fun i he => ramp_one u.pos (hx i he))).trans
    apply mul_le_mul_of_nonneg_left _ h.1.le
    apply sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_left (add_le_add (lifted_value h x e.1) (lifted_value h x e.2))
      (sq_nonneg _)
  · have hk : 0 < stiffness d := h.1
    have hv : 0 ≤ liftRisk d := by unfold liftRisk; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (u.edge h.1 (show B.bonds ⊆ bonds n from subset_rfl)) (add_nonneg hv hv))
    rw [slopeEnergy,mul_assoc,sum_mul,integral_const_mul,integral_finsetSum _ hi]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun e he => (hc e he).2) h.1.le

end Debye.Slits
