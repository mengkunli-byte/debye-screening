import DBBlockPoincare
import DBGibbsGreen

/-! A discrete Sobolev bound on a reflecting interval, with an arbitrary
smoothing length up to the diameter. No mesh-dependent error. -/
open Finset MeasureTheory
noncomputable section
namespace Debye.Mass
open Grid

def steps (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun e => e.1.val+1=e.2.val

variable {n : ℕ} {r : ℝ}

def oneCost (x : Fin n → ℝ) := ∑ e ∈ steps n,(x e.1-x e.2)^2

lemma variation (x : Fin n → ℝ) (i j : Fin n) :
    x i - x j ≤ ∑ e ∈ steps n,|x e.1-x e.2| := by
  suffices h : |x i-x j| ≤ ∑ e ∈ steps n, |x e.1-x e.2| from
    (le_abs_self _).trans h
  have go (a b : Fin n) (h : a.val ≤ b.val) :
      |x a-x b| ≤ ∑ e ∈ steps n, |x e.1-x e.2| := by
    let p (k : ℕ) := if h : k < n then (⟨k,h⟩ : Fin n) else a
    let E (k : ℕ) := (p k,p (k+1))
    have he : (∑ k ∈ Ico a.val b.val, (x (p k) - x (p (k+1)))) = x a - x b := by
      simpa only [neg_sub_neg, p, dite_true, a.isLt, b.isLt,Fin.eta] using
        sum_Ico_sub (fun k => -x (p k)) h
    have hi : Set.InjOn E ↑(Ico a.val b.val) := by
      intro k hk l hl e
      have hv := (mem_Ico.mp hk).2.trans b.isLt
      have hw := (mem_Ico.mp hl).2.trans b.isLt
      simpa only [E,p,dite_eq_left hv,dite_eq_left hw] using congrArg (fun z => z.1.val) e
    have hh : (Ico a.val b.val).image E ⊆ steps n := by
      refine image_subset_iff.mpr fun k hk => ?_
      have hv := (mem_Ico.mp hk).2
      have h1 : k < n := by omega
      have h2 : k+1 < n := by omega
      simp [steps,E,p,h1,h2]
    rw [←he]
    apply (abs_sum_le_sum_abs _ _).trans
    have hh' := sum_le_sum_of_subset_of_nonneg (f:=fun e => |x e.1-x e.2|)
      hh (fun _ _ _ => abs_nonneg _)
    rw [sum_image hi] at hh'
    exact hh'
  rcases le_total i.val j.val with h|h
  · exact go i j h
  · rw [abs_sub_comm]
    exact go j i h

lemma line_sob (hr : 0 ≤ r) (hn : r ≤ n) (x : Fin n → ℝ) (i : Fin n) :
    r * (x i)^2 ≤ 3 * (∑ j,(x j)^2) + r^2 * oneCost x := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt i.isLt
  have h0 : r*(x i)^2 ≤ (∑ j,(x j)^2) + r*(∑ e ∈ steps n, |(x e.1)^2-(x e.2)^2|) := by
    apply le_of_mul_le_mul_left _ hn0
    have h := sum_le_sum (s:=univ) fun j _ => variation (fun j => (x j)^2) i j
    rw [sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h
    have h' := mul_le_mul_of_nonneg_left h hr
    have h'' := mul_le_mul_of_nonneg_right hn (sum_nonneg (s:=univ) fun j _ => sq_nonneg (x j))
    linarith only [h',h'']
  have h₁ : (∑ e ∈ steps n,(x e.1)^2) ≤ ∑ j,(x j)^2 := by
    have hi : Set.InjOn Prod.fst (↑(steps n) : Set (Fin n × Fin n)) := by
      rintro ⟨a,b⟩ h ⟨c,d⟩ h' e
      simp only [steps,mem_coe,mem_filter] at h h'
      exact Prod.ext e (Fin.ext (by dsimp at *;omega))
    rw [←sum_image (f:=fun j => (x j)^2) hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h₂ : (∑ e ∈ steps n,(x e.2)^2) ≤ ∑ j,(x j)^2 := by
    have hi : Set.InjOn Prod.snd (↑(steps n) : Set (Fin n × Fin n)) := by
      rintro ⟨a,b⟩ h ⟨c,d⟩ h' e
      simp only [steps,mem_coe,mem_filter] at h h'
      exact Prod.ext (Fin.ext (by dsimp at *;omega)) e
    rw [←sum_image (f:=fun j => (x j)^2) hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have aux (a b : ℝ) : r*|a^2-b^2| ≤ a^2 + b^2 + r^2 * (a-b)^2 := by
    rw [←abs_of_nonneg hr,←abs_mul,abs_of_nonneg hr,abs_le]
    constructor <;> nlinarith only [sq_nonneg (r*(a-b)+a+b),sq_nonneg (r*(a-b)-a-b),
      sq_nonneg (a-b),sq_nonneg (r*(a-b))]
  have h3 := sum_le_sum (s:=steps n) (fun e _ => aux (x e.1) (x e.2))
  simp only [sum_add_distrib,←mul_sum] at h3
  unfold oneCost
  linarith only [h0,h₁,h₂,h3]

end Debye.Mass
