import DBMassChange
import DBMassSheet
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace Debye.Mass
open RealBox Grid Cross
variable {n : ℕ} {d a t y : ℝ}

def credit (p : Site n) (d a t : ℝ) (x : Heights n) :=
  -t/2 * cap x - log (baseZ p d a t)

lemma credit_int [NeZero n] (p : Site n) (hd : 0 < d) (a t : ℝ) :
    Integrable (credit p d a t) (freeLaw p d a) := by
  have := freeLaw_prob p hd a
  exact ((cap_int p hd a).1.const_mul _).sub (integrable_const _)

lemma credit_eq [NeZero n] (p : Site n) (hd : 0 < d) (a t : ℝ) :
    (∫ x,credit p d a t x ∂freeLaw p d a) =
      -t/2 * (∫ x,cap x ∂freeLaw p d a) - log (baseZ p d a t) := by
  have := freeLaw_prob p hd a
  unfold credit
  rw [integral_sub ((cap_int p hd a).1.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul]

lemma credit_paid [NeZero n] (p : Site n) (hd : 0 < d) (ha : 0 ≤ a) (ht : 0 < t)
    (f : Heights n → ℝ) (hf : Measurable f) (h01 : ∀ x,0 ≤ f x ∧ f x ≤ 1) :
    (∫ x,exp (credit p d a t x) * f (principalX x) ∂freeLaw p d a) ≤
      ∫ x,f x ∂(box n d a t .N).law := by
  have he := baseZ_pos p hd a ht
  simp only [credit,exp_sub,exp_log he,div_mul_eq_mul_div,integral_div]
  rw [div_le_iff₀ he,mul_comm _ (baseZ p d a t)]
  simpa only [div_mul_eq_mul_div] using sheet_bound p hd ha ht f hf h01

lemma credit_exp [NeZero n] (p : Site n) (hd : 0 < d) (ha : 0 ≤ a) (ht : 0 < t) :
    Integrable (fun x => exp (credit p d a t x)) (freeLaw p d a) ∧
    (∫ x,exp (credit p d a t x) ∂freeLaw p d a) ≤ 1 := by
  have := freeLaw_prob p hd a
  have := (box n d a t .N).prob (grounded _ _ _ _ _ hd ht.le (Or.inr ht))
  constructor
  · apply (integrable_const (exp (-log (baseZ p d a t)))).mono'
    · exact ((cap_meas.const_mul _).sub_const _).exp.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp,credit]
    linarith only [mul_nonneg ht.le (cap_nn x)]
  simpa using credit_paid p hd ha ht (fun _ => 1) measurable_const
    (fun _ => ⟨zero_le_one,le_rfl⟩)

lemma log_lower [NeZero n] (p : Site n) (hd : 0 < d) (ha : 0 ≤ a) (ht : 0 < t) :
    -t/2 * (∫ x,cap x ∂freeLaw p d a) ≤ log (baseZ p d a t) := by
  have := freeLaw_prob p hd a
  obtain ⟨hi,hu⟩ := credit_exp p hd ha ht
  have hc := credit_int p hd a t
  have h := (integral_mono (hc.add (integrable_const 1)) hi
    (fun x => add_one_le_exp (credit p d a t x))).trans hu
  simp only [Pi.add_apply] at h
  rw [integral_add hc (integrable_const _),integral_const,probReal_univ,one_smul,
    credit_eq p hd] at h
  linarith only [h]

theorem price [NeZero n] (p : Site n) (hd : 0 < d) (ha : 0 ≤ a) (ht : 0 < t)
    (hy : 1 < y) :
    (∫ x, a * ∑ i,cos (x i) ∂(box n d a t .N).law) -
      (∫ x, a * ∑ i,cos (x i) ∂freeLaw p d a) ≤
    (extra (t*n^2) + t/2 * ((∫ x,V x ∂freeLaw p d a) -
      (∫ x,V x ∂(box n d (y*a) t .N).law) +
      (n:ℝ)^2*(π^2/2)*(∫ x,1-cos (averageH x) ∂freeLaw p d a))) / (y-1) +
    ((∫ x, a * ∑ i,cos (x i) ∂freeLaw p d (y*a)) -
      (∫ x, a * ∑ i,cos (x i) ∂freeLaw p d a)) := by
  have hl := log_lower p hd ha ht
  have hu := log_upper p hd (show 0 ≤ y*a from mul_nonneg (by linarith) ha) ht
  have hq := price_shift p hd ha ht hy
  rw [(cap_int p hd a).2] at hl
  rw [← sub_le_iff_le_add,le_div_iff₀ (by linarith : 0 < y-1)]
  linarith only [hl,hu,hq]

#print axioms price
end Debye.Mass
