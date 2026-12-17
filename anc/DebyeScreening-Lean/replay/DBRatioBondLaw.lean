import DBRatioPatch

/-!
The finite Edwards–Sokal splitting on the *real* field, for the sign
of each coordinate. The closed-bond probability equals 1 on unlike
signs, and exp(-2 K |x_i| |x_j|) on like signs. This file uses no
disintegration or zero-measure conditional event.
-/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι) (S : Finset (ι × ι))

def shutLog (x : ι → ℝ) (e : ι × ι) :=
  -B.K * (|x e.1*x e.2| + x e.1*x e.2)

def bondProb (x : ι → ℝ) :=
  (∏ e ∈ S, (1-Real.exp (B.shutLog x e))) *
  ∏ e ∈ B.bonds \ S, Real.exp (B.shutLog x e)

omit [Fintype ι] in
lemma bondProd (x : ι → ℝ) : ∑ S ∈ B.bonds.powerset, B.bondProb S x = 1 := by
  have h := prod_add (fun e => 1-Real.exp (B.shutLog x e))
    (fun e => Real.exp (B.shutLog x e)) B.bonds
  simpa only [bondProb,sub_add_cancel,prod_const_one] using h.symm

omit [Fintype ι] in
lemma bondProb_pos (h : B.Grounded) (x : ι → ℝ) : 0 ≤ B.bondProb S x := by
  refine mul_nonneg (prod_nonneg fun e _ => sub_nonneg.mpr ?_)
    (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.1.le)
    (neg_le_iff_add_nonneg.mp (neg_le_abs _))

omit [Fintype ι] in
lemma bondProb_le (h : B.Grounded) (hS : S ∈ B.bonds.powerset) (x : ι → ℝ) :
    B.bondProb S x ≤ 1 := by
  rw [← B.bondProd x]
  exact single_le_sum (f:=fun S => B.bondProb S x) (fun S _ => B.bondProb_pos S h x) hS

omit [Fintype ι] in
lemma bondProb_cont : Continuous (B.bondProb S) := by
  unfold bondProb shutLog
  fun_prop

def closedCross (x : ι → ℝ) (e : ι × ι) :=
  - B.K * ((x e.1)^2 + (x e.2)^2 + 2*|x e.1 * x e.2|) / 2

def jointLog (x : ι → ℝ) :=
  B.phaseSum x - (∑ i, B.mass i*(x i)^2)/2 -
    (∑ e ∈ S,B.K*(x e.1-x e.2)^2)/2 +
    ∑ e ∈ B.bonds \ S,B.closedCross x e

lemma weight_bond (hS : S ⊆ B.bonds) (x : ι → ℝ) :
    B.weight x * B.bondProb S x = Real.exp (B.jointLog S x) *
      (∏ e ∈ S, (1-Real.exp (B.shutLog x e))) := by
  unfold weight bondProb
  rw [← Real.exp_sum, mul_comm (∏ e ∈ S, (1-Real.exp (B.shutLog x e))),
    ← mul_assoc, ← Real.exp_add]
  congr 2
  unfold q jointLog
  rw [← sum_sdiff hS (f := fun e => B.K * (x e.1 - x e.2)^2)]
  have he : (∑ e ∈ B.bonds \ S,B.closedCross x e) =
      ∑ e ∈ B.bonds \ S, (B.shutLog x e - B.K * (x e.1-x e.2)^2 / 2) :=
    sum_congr rfl fun e _ => by unfold closedCross shutLog; ring
  rw [he, sum_sub_distrib, ← sum_div]
  ring

def Stable (I : ι → Prop) := ∀ e ∈ S, I e.1 ↔ I e.2

variable (I : ι → Prop)

lemma bond_invariant (hS : S ⊆ B.bonds) (hc : Stable S I)
    (u : InPatch I) (z : Exterior I) :
    B.weight (join I (-u) z) * B.bondProb S (join I (-u) z) =
    B.weight (join I u z) * B.bondProb S (join I u z) := by
  rw [B.weight_bond S hS,B.weight_bond S hS]
  have hsq (i) : (join I (-u) z i)^2 = (join I u z i)^2 := by
    by_cases h : I i <;> simp [join_at,h]
  have ha (i) : |join I (-u) z i| = |join I u z i| := by
    by_cases h : I i <;> simp [join_at,h]
  have he (e) (h : e ∈ S) :
      join I (-u) z e.1 * join I (-u) z e.2 = join I u z e.1 * join I u z e.2 ∧
      (join I (-u) z e.1 - join I (-u) z e.2)^2 = (join I u z e.1 - join I u z e.2)^2 := by
    by_cases h₁ : I e.1
    · simp only [join_at,h₁,(hc e h).mp h₁, ↓reduceDIte, Pi.neg_apply,neg_mul_neg,true_and]
      ring
    · simp [join_at,h₁,mt (hc e h).mpr h₁]
  congr 1
  · congr 1
    unfold jointLog phaseSum closedCross
    simp only [hsq,abs_mul,ha]
    have hp : ∀ i, Real.cos (join I (-u) z i) = Real.cos (join I u z i) := by
      intro i
      by_cases h : I i <;> simp [join_at,h]
    simp only [hp]
    rw [sum_congr (s₁:=S) (s₂:=S) (f:=fun e => B.K*(join I (-u) z e.1-join I (-u) z e.2)^2)
      (g:=fun e => B.K*(join I u z e.1-join I u z e.2)^2) rfl (fun e h => by rw [(he e h).2])]
  exact prod_congr rfl fun e h => by unfold shutLog; rw [(he e h).1]

end Debye.RealBox
