import DBMassHigh
import DBMassWinding
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace Debye.Mass
open RealBox Grid Cross
variable {n : ℕ} {d a t y : ℝ}

/-- Principal-sheet full energy, with the squared angular remainder
majorized by a multiple of its one-charge loss. -/
def cap (x : Heights n) := V x + (n:ℝ)^2 * (π^2/2) * (1-cos (averageH x))

lemma cap_meas : Measurable (cap (n:=n)) := by
  unfold cap V W Grid.centered averageH
  fun_prop

lemma cap_principal [NeZero n] (x : Heights n) : W (principalX x) ≤ cap x := by
  rw [W_principal,cap,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (principal_cos _) (sq_nonneg _))

lemma cap_nn [NeZero n] (x : Heights n) : 0 ≤ cap x :=
  (show 0 ≤ W (principalX x) from sum_nonneg fun _ _=>sq_nonneg _).trans (cap_principal _)

lemma cap_int [NeZero n] (p : Site n) (hd : 0 < d) (a : ℝ) :
    Integrable cap (freeLaw p d a) ∧
    (∫ x,cap x ∂freeLaw p d a) =
      (∫ x,V x ∂freeLaw p d a) +
       (n:ℝ)^2 * (π^2/2) * (∫ x,1-cos (averageH x) ∂freeLaw p d a) := by
  have := freeLaw_prob p hd a
  have hi : Integrable (fun x => 1-cos (averageH x)) (freeLaw p d a) :=
    (integrable_const (2:ℝ)).mono' (by unfold averageH;fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
      linarith [neg_one_le_cos (averageH x)])
  have hu := hi.const_mul ((n:ℝ)^2 * (π^2/2))
  obtain h := v_free hd p a
  exact ⟨h.add hu, by unfold cap; rw [integral_add h hu,integral_const_mul]⟩

/-- Reverse tangent bound on the folded partition function. -/
lemma log_upper [NeZero n] (p : Site n) (hd : 0 < d) (ha : 0 ≤ a) (ht : 0 < t) :
    log (baseZ p d a t) ≤ extra (t*n^2) - t/2 * (∫ x,V x ∂(box n d a t .N).law) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have htn : 0 < t*(n:ℝ)^2 := by positivity
  have hp := freeLaw_prob p hd a
  have he := baseZ_pos p hd a ht
  let u := extra (t*n^2)
  have hb (x : Heights n) : ‖funding t x‖ ≤ 1+u := by
    rw [Real.norm_eq_abs,abs_of_nonneg (funding_nn _ _)]
    exact (funding_le ht x).trans (theta_le htn _)
  have hi : Integrable (funding t) (freeLaw p d a) :=
    (integrable_const _).mono' (funding_meas t).aestronglyMeasurable (ae_of_all _ hb)
  have hj := (v_free hd p a).bdd_mul (funding_meas t).aestronglyMeasurable (ae_of_all _ hb)
  let Z := baseZ p d a t
  have hs : (∫ x, funding t x * (log Z + 1) + (t/2)*(funding t x * V x) ∂freeLaw p d a)
      ≤ ∫ _x, Z*(1+u) ∂freeLaw p d a := by
    refine integral_mono ((hi.mul_const _).add (hj.const_mul _)) (integrable_const _) ?_
    intro x
    calc
      _ = funding t x * ((log Z + t/2 * V x) + 1) := by ring
      _ ≤ funding t x * exp (log Z + t/2 * V x) :=
        mul_le_mul_of_nonneg_left (add_one_le_exp _) (funding_nn _ _)
      _ = Z * theta (t*n^2) (averageH x) := by
        rw [funding,exp_add,exp_log he]
        have e : exp (-t/2*V x) * exp (t/2*V x) = 1 := by rw [← exp_add];ring_nf;simp
        linear_combination Z*theta (t*n^2) (averageH x)*e
      _ ≤ _ := mul_le_mul_of_nonneg_left (theta_le htn _) he.le
  rw [integral_add (hi.mul_const _) (hj.const_mul _),integral_mul_const,integral_const_mul,
    revenue_one p hd ha ht,revenue p hd ha ht (F:=V) (by unfold V W Grid.centered averageH;fun_prop)
      V_step (fun x => sum_nonneg fun _ _ => sq_nonneg _)
      (v_law _ (grounded _ _ _ _ _ hd ht.le (Or.inr ht))),integral_const] at hs
  simp only [probReal_univ,one_smul] at hs
  apply le_of_mul_le_mul_left _ he
  unfold Z u at hs
  linarith only [hs]

end Debye.Mass
