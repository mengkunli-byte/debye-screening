import DBHardyBudget
open Finset
noncomputable section
namespace Debye.Grid
open Shell
variable {n m r : ℕ}



lemma holder_tent {b:ℝ} (hb:0<b) (x y:ℝ) :
    (x+y)^2≤(1+b)*x^2+(1+1/b)*y^2 := by
  field_simp
  nlinarith only [sq_nonneg (b*x-y)]

lemma edge_tent_sharp {b:ℝ} (hb:0<b) {s t:ℕ} (h:s≤t+1 ∧ t≤s+1) (x y a:ℝ) :
    ((tent r s : ℝ)*(x-a)-(tent r t:ℝ)*(y-a))^2 ≤
       (1+b)*(r:ℝ)^2*(x-y)^2 + (1+1/b)*(x-a)^2 := by
  let u : ℝ := tent r s
  let v : ℝ := tent r t
  have hu : u≤v+1 := by unfold u v; exact_mod_cast (by unfold tent; omega :
    tent r s ≤ tent r t+1)
  have hv : v≤u+1 := by unfold u v; exact_mod_cast (by unfold tent; omega :
    tent r t ≤ tent r s+1)
  have hr : v≤r := by unfold v; exact_mod_cast (min_le_left r (2*r-t))
  have h0 : 0≤v := Nat.cast_nonneg _
  have hsq : (u-v)^2≤1 := by nlinarith
  have hv' : v^2≤ (r:ℝ)^2 := by gcongr
  change (u*(x-a)-v*(y-a))^2 ≤ _

  refine le_trans (le_of_eq (congrArg (·^2) <|
    show u*(x-a)-v*(y-a)=v*(x-y)+(u-v)*(x-a) by ring)) ((holder_tent hb _ _).trans ?_)
  rw [mul_pow,mul_pow]
  nlinarith only [
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg (x-a)))
      (by positivity : 0≤1+1/b),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv' (sq_nonneg (x-y)))
      (by positivity : 0≤1+b)]
lemma localize_budget {b:ℝ} (hb:0<b) (i:Site n) (hr:0<r) (x:Heights n) :
    grad (localize i r x) ≤ (1+b) * grad x + (1+1/b)*2*(cutoffMass i r x / (r:ℝ)^2) := by
  let g (j:Site n) := if shellIdx i j ≤ 2*r then (x j - centreMean i r x)^2 else 0
  have hg : ∀ j, 0 ≤ g j := by intro j; unfold g; split <;> positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r:ℝ)^2)
  have he (e) (hm : e ∈ bonds n) : (r:ℝ)^2 * diffCost (localize i r x) e ≤
      (1+b)*(r:ℝ)^2 * diffCost x e + (1+1/b)*g e.1 := by
    have h := gap_shell i e hm
    by_cases hs : shellIdx i e.1 ≤ 2*r
    · simp only [diffCost,localize,g,ite_eq_left hs,← sub_div,div_pow,
        mul_div_cancel₀ _ (by positivity : (r:ℝ)^2≠0)]
      exact edge_tent_sharp hb h _ _ _
    · have ha : tent r (shellIdx i e.1) = 0 := by unfold tent; omega
      have hb : tent r (shellIdx i e.2) = 0 := by unfold tent; omega
      simp only [diffCost,localize,ha,hb,Nat.cast_zero,zero_mul,zero_div,sub_zero,
        zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (mul_nonneg (by positivity) (hg _))
  unfold grad
  rw [mul_sum]
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  have hw := tail_sum g hg
  unfold g at hw
  rw [←sum_filter (s:=univ)] at hw

  change (1+b)*_ * grad x + _ ≤ _
  have hx : (∑e∈bonds n,g e.1)≤2*cutoffMass i r x := hw
  have he := mul_le_mul_of_nonneg_left hx (show 0≤1+1/b by positivity)
  apply le_trans (add_le_add le_rfl he)
  exact le_of_eq (by unfold grad; field_simp)

theorem localized (m:ℕ) (hm:0<m) {b:ℝ} (hb:0<b) :
   ∃ L:ℕ, ∀ {n:ℕ} (i:Site n) (x:Heights n), ∃ r:ℕ, m≤r ∧ 2*r≤L ∧
      grad (localize i r x) ≤ (1+b)*grad x := by
  let a := b/2
  have ha : 0<a := by unfold a; positivity
  obtain ⟨L,hL⟩ := budget_scale m hm (show 0 < a/((1+1/a)*2) by positivity)
  refine ⟨L,?_⟩
  intro n i x
  obtain ⟨r,h1,h2,h3⟩ := hL i x
  refine ⟨r,h1,h2,(localize_budget ha i (hm.trans_le h1) x).trans ?_⟩
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by positivity)))
  rw [← mul_assoc ((1+1/a)*2),mul_div_cancel₀ _ (show (1+1/a)*2≠0 by positivity)]
  unfold a; exact le_of_eq (by ring)

end Debye.Grid

