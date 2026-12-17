import DBMassPressure
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace Debye.Mass
open RealBox Grid Cross
variable {n : ℕ} {d a t y : ℝ}

/-- A one-sided Hellinger tangent, avoiding division by a test function. -/
lemma gain_fee {f s : ℝ} (hf : 0 ≤ f) (hf1 : f ≤ 1) (hs : 0 < s) (x : ℝ) :
    s * (f - exp x * f) ≤ (exp x - 1 - x) + s^2 := by
  let u := exp (x/2)
  have hu : exp x = u^2 := by unfold u; rw [sq,←exp_add]; congr 1; ring
  have ht : (1-u)^2 ≤ exp x - 1 - x := by
    rw [hu]
    have h : x/2+1 ≤ u := add_one_le_exp _
    linarith
  calc
    _ ≤ 2*(s*f)*(1-u) := by
      rw [hu]
      linarith only [mul_nonneg (mul_nonneg hs.le hf) (sq_nonneg (1-u))]
    _ ≤ (1-u)^2 + (s*f)^2 := by linarith only [sq_nonneg (1-u-s*f)]
    _ ≤ _ := add_le_add ht (pow_le_pow_left₀ (mul_nonneg hs.le hf)
      (mul_le_of_le_one_right hs.le hf1) 2)

theorem transfer [NeZero n] (p : Site n) (hd : 0 < d) (ha : 0 ≤ a) (ht : 0 < t)
    {ε : ℝ} (hε : 0 < ε)
    (h : extra (t*n^2) + t/2 * ((∫ x,V x ∂freeLaw p d a) -
      (∫ x,V x ∂(box n d a t .N).law) +
      (n:ℝ)^2*(π^2/2)*(∫ x,1-cos (averageH x) ∂freeLaw p d a)) ≤ ε^2/4)
    (f : Heights n → ℝ) (hf : Measurable f) (h01 : ∀ v,0 ≤ f v ∧ f v ≤ 1) :
    (∫ x,f (principalX x) ∂freeLaw p d a) ≤ (∫ x,f x ∂(box n d a t .N).law) + ε := by
  have := freeLaw_prob p hd a
  let δ := ε/2
  have hδ : 0 < δ := by unfold δ;positivity
  let μ := freeLaw p d a
  let g := fun x => f (principalX x)
  let D := credit p d a t
  have hi := credit_int p hd a t
  obtain ⟨hc,hl⟩ := credit_exp p hd ha ht
  have he : -(∫ x,D x ∂μ) ≤ ε^2/4 := by
    unfold μ D
    rw [credit_eq p hd,(cap_int p hd a).2]
    linarith only [h,log_upper p hd ha ht]
  have hg : Measurable g := hf.comp principalLift_meas
  have hu : Integrable g μ := bounded_real hg (fun x => h01 _)
  have hp : Integrable (fun x => exp (D x) * g x) μ := by
    simp_rw [mul_comm (exp _)]
    exact hc.bdd_mul hg.aestronglyMeasurable (ae_of_all _ fun x => by
      unfold g
      rw [Real.norm_eq_abs,abs_of_nonneg (h01 _).1]
      exact (h01 _).2)
  have hw : (∫ x,δ * (g x - exp (D x) * g x) ∂μ) ≤
      ∫ x, (exp (D x) - 1 - D x) + δ^2 ∂μ :=
    integral_mono ((hu.sub hp).const_mul _)
      (((hc.sub (integrable_const (1:ℝ))).sub hi).add (integrable_const _))
      (fun x => gain_fee (h01 _).1 (h01 _).2 hδ _)
  have hi' : Integrable (fun x => exp (D x) - 1) μ := hc.sub (integrable_const _)
  have hj' : Integrable (fun x => exp (D x) - 1 - D x) μ := hi'.sub hi
  rw [integral_const_mul,integral_sub hu hp,
    integral_add hj' (integrable_const _),
    integral_sub hi' hi,
    integral_sub hc (integrable_const _),integral_const,integral_const,
    probReal_univ,one_smul,one_smul] at hw
  have hb := credit_paid p hd ha ht f hf h01
  apply le_of_mul_le_mul_left _ hδ
  simp only [g,D,μ,δ] at hw he ⊢
  linarith only [hw,hl,he,mul_le_mul_of_nonneg_left hb hε.le]

#print axioms transfer
end Debye.Mass
