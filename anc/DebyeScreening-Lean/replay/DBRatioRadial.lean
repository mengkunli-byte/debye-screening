import DBRatioIsing

/-!
# Log-supermodularity of the magnitude density

No differentiation in the couplings is needed. In the product of the
two sign sums, first fix the pointwise *relative* sign η. At each bond
sorting the radii now makes the new Ising coupling at least the absolute
value of the old one. High-temperature comparison finishes the argument.
-/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox
open Spin
variable {ι : Type} [Fintype ι] (B : RealBox ι)

def evenPart (r : ι → ℝ) :=
  B.phaseSum r - ((∑ i,B.mass i*(r i)^2) +
    ∑ e ∈ B.bonds,B.K*((r e.1)^2+(r e.2)^2))/2

def orbit (r : ι → ℝ) := ∑ s : Signs ι, B.weight (spin s r)

def coupling (r t : ι → ℝ) (η : Signs ι) (e : ι × ι) :=
  B.K*(r e.1*r e.2 + pair η e * (t e.1*t e.2))

lemma even_spin (r : ι → ℝ) (s : Signs ι) :
    B.evenPart (spin s r) = B.evenPart r := by
  have hc (i) : Real.cos (spin s r i) = Real.cos (r i) := by
    cases hs : s i <;> simp [spin,Spin.val,hs]
  simp only [evenPart,phaseSum,hc]
  simp [spin,mul_pow]

lemma weight_spin (r : ι → ℝ) (s : Signs ι) :
    B.weight (spin s r) = Real.exp (B.evenPart r +
      ∑ e ∈ B.bonds,B.K*(r e.1*r e.2)*pair s e) := by
  rw [← B.even_spin r s]
  have h : (∑ e ∈ B.bonds,B.K*(spin s r e.1-spin s r e.2)^2) =
      (∑ e ∈ B.bonds,B.K*((spin s r e.1)^2+(spin s r e.2)^2)) -
      2 * ∑ e ∈ B.bonds,B.K*(r e.1*r e.2)*pair s e := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by unfold spin pair; ring
  rw [weight,q,h,evenPart]
  congr 1
  ring

lemma orbit_pair (r t : ι → ℝ) :
    B.orbit r * B.orbit t =
      Real.exp (B.evenPart r+B.evenPart t) *
        ∑ η : Signs ι,ising B.bonds (B.coupling r t η) := by
  unfold orbit ising
  rw [sum_mul, sum_comm (s:=univ) (f:=fun η s =>
    Real.exp (∑ e ∈ B.bonds,B.coupling r t η e * pair s e))]
  simp only [mul_sum]
  apply sum_congr rfl
  intro s _
  symm
  refine Fintype.sum_equiv (toggle s) _ _ ?_
  intro η
  rw [B.weight_spin,B.weight_spin,←Real.exp_add,←Real.exp_add]
  congr 1
  rw [add_add_add_comm (B.evenPart r) _ (B.evenPart t), ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [pair_mul,coupling]
  ring

private lemma sorted_atom (f : ℝ → ℝ) (x y : ℝ) :
    f (x ⊔ y) + f (x ⊓ y) = f x + f y := by
  rcases le_total x y with h|h
  · rw [sup_eq_right.mpr h,inf_eq_left.mpr h,add_comm]
  · rw [sup_eq_left.mpr h,inf_eq_right.mpr h]

lemma even_sort (r t : ι → ℝ) :
    B.evenPart (r ⊔ t) + B.evenPart (r ⊓ t) = B.evenPart r + B.evenPart t := by
  have hp : B.phaseSum (r ⊔ t) + B.phaseSum (r ⊓ t) = B.phaseSum r + B.phaseSum t := by
    rw [phaseSum,phaseSum,phaseSum,phaseSum,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => sorted_atom (fun z => B.activity i*Real.cos z) _ _
  have hm : (∑ i,B.mass i*((r ⊔ t) i)^2) + (∑ i,B.mass i*((r ⊓ t) i)^2) =
      (∑ i,B.mass i*(r i)^2) + (∑ i,B.mass i*(t i)^2) := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => sorted_atom (fun z => B.mass i*z^2) _ _
  let P (x : ι → ℝ) := ∑ e ∈ B.bonds,B.K*((x e.1)^2+(x e.2)^2)
  have he : P (r ⊔ t) + P (r ⊓ t) = P r + P t := by
    unfold P
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    simp only [Pi.sup_apply,Pi.inf_apply,←mul_add]
    congr 1
    linarith only [sorted_atom (fun z => z^2) (r e.1) (t e.1),
      sorted_atom (fun z => z^2) (r e.2) (t e.2)]
  unfold evenPart
  unfold P at he
  linarith only [hp,hm,he]

private lemma sort_pair {x y u v s : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : |s| = 1) :
    |x*y+s*(u*v)| ≤ (x ⊔ u)*(y ⊔ v) + s*((x ⊓ u)*(y ⊓ v)) := by
  rcases le_total 0 s with h'|h'
  · rw [(abs_of_nonneg h').symm.trans h,one_mul,one_mul,abs_of_nonneg (by positivity)]
    rcases le_total x u with a|a <;> rcases le_total y v with b|b
    · rw [sup_eq_right.mpr a,inf_eq_left.mpr a,sup_eq_right.mpr b,inf_eq_left.mpr b,add_comm]
    · rw [sup_eq_right.mpr a,inf_eq_left.mpr a,sup_eq_left.mpr b,inf_eq_right.mpr b]
      linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
    · rw [sup_eq_left.mpr a,inf_eq_right.mpr a,sup_eq_right.mpr b,inf_eq_left.mpr b]
      linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
    · rw [sup_eq_left.mpr a,inf_eq_right.mpr a,sup_eq_left.mpr b,inf_eq_right.mpr b]
  · have hs : s = -1 := by linarith only [(abs_of_nonpos h').symm.trans h]
    rw [hs,neg_one_mul,neg_one_mul,abs_le]
    have h₁ : x*y ≤ (x ⊔ u)*(y ⊔ v) :=
      mul_le_mul le_sup_left le_sup_left hy (hx.trans le_sup_left)
    have h₂ : u*v ≤ (x ⊔ u)*(y ⊔ v) :=
      mul_le_mul le_sup_right le_sup_right hv (hx.trans le_sup_left)
    have h₃ : (x ⊓ u)*(y ⊓ v) ≤ x*y :=
      mul_le_mul inf_le_left inf_le_left (le_inf hy hv) hx
    have h₄ : (x ⊓ u)*(y ⊓ v) ≤ u*v :=
      mul_le_mul inf_le_right inf_le_right (le_inf hy hv) hu
    constructor <;> linarith

theorem orbit_sort (hk : 0 ≤ B.K) {r t : ι → ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    B.orbit r * B.orbit t ≤ B.orbit (r ⊔ t) * B.orbit (r ⊓ t) := by
  rw [orbit_pair,orbit_pair,even_sort]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine sum_le_sum fun η _ => ising_le _ (fun e => ?_)
  simp only [coupling,abs_mul B.K,abs_of_nonneg hk, Pi.sup_apply,Pi.inf_apply]
  exact mul_le_mul_of_nonneg_left
    (sort_pair (hr e.1) (hr e.2) (ht e.1) (ht e.2) (pair_abs η e)) hk

end Debye.RealBox
