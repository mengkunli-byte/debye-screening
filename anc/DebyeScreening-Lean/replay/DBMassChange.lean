import DBMassBound
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace Debye.Mass
open RealBox Grid Cross
variable {n : ℕ} {d a t y : ℝ}

lemma tilt_tangent {μ : Measure (Heights n)} [IsProbabilityMeasure μ]
    {F : Heights n → ℝ} {c : ℝ} (hi : Integrable F μ) (hc : 0 < c)
    (he : (∫ x,exp (F x) ∂μ) = c) : (∫ x,F x ∂μ) ≤ log c := by
  have hj : Integrable (fun x => exp (F x)) μ := by
    by_contra hn
    rw [integral_undef hn] at he
    exact hc.ne he
  have hs : (∫ x,F x + (1-log c) ∂μ) ≤ ∫ x,exp (F x)/c ∂μ := by
    refine integral_mono (hi.add (integrable_const _)) (hj.div_const c) ?_
    intro x
    simpa only [exp_sub,exp_log hc,show F x - log c + 1 = F x + (1-log c) by ring] using
      add_one_le_exp (F x-log c)
  rw [integral_add hi (integrable_const _),integral_const,integral_div,he,div_self hc.ne'] at hs
  simp only [probReal_univ,one_smul] at hs
  linarith only [hs]

lemma fee_int {μ : Measure (Heights n)} [IsProbabilityMeasure μ] (a : ℝ) :
    Integrable (fun x => a * ∑ i,cos (x i)) μ := by
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  exact (integrable_const (1:ℝ)).mono' ((measurable_pi_apply i).cos.aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

lemma massive_price (hd : 0 < d) (ht : 0 < t) (a y : ℝ) :
    (y-1)*(∫ x,a * ∑ i,cos (x i) ∂(box n d a t .N).law) ≤
      log (box n d (y*a) t .N).Z - log (box n d a t .N).Z := by
  let B := box n d a t .N
  have hg := grounded n d a t .N hd ht.le (Or.inr ht)
  have h1 := B.Z_pos hg
  have h2 := (box n d (y*a) t .N).Z_pos (grounded _ _ _ _ _ hd ht.le (Or.inr ht))
  have := B.prob hg
  rw [←integral_const_mul,← log_div h2.ne' h1.ne']
  refine tilt_tangent ((fee_int _).const_mul _) (div_pos h2 h1) ?_
  rw [RealBox.eval]
  have e (x : Heights n) :
      B.weight x * exp ((y-1)*(a * ∑ i,cos (x i))) = (box n d (y*a) t .N).weight x := by
    unfold B weight
    rw [← exp_add]
    simp only [phaseSum,q,box,← mul_sum]
    congr 1
    ring
  unfold B at e
  simp_rw [e]
  rfl

lemma free_price (p : Site n) (hd : 0 < d) (ha : 0 ≤ a) (hy : 1 < y) :
    (1-y)*(∫ x,a * ∑ i,cos (x i) ∂freeLaw p d (y*a)) ≤
      log (stripZ p d a) - log (stripZ p d (y*a)) := by
  have hya : 0 ≤ y*a := mul_nonneg (by linarith) ha
  have h1 := stripZ_pos p hd hya
  have h2 := stripZ_pos p hd ha
  have := freeLaw_prob p hd (y*a)
  rw [←integral_const_mul,← log_div h2.ne' h1.ne']
  refine tilt_tangent ((fee_int _).const_mul _) (div_pos h2 h1) ?_
  rw [eq_div_iff h1.ne',mul_comm,← strip_big p hd hya _ (by fun_prop) (by
    intro x k
    simp [step,mul_comm (2*π) _,Real.cos_add_int_mul_two_pi])]
  have e (x : Heights n) :
      (box n d (y*a) 0 .N).weight x * exp ((1-y)*(a * ∑ i,cos (x i))) =
        (box n d a 0 .N).weight x := by
    unfold weight
    rw [← exp_add]
    simp only [phaseSum,q,box,← mul_sum]
    congr 1
    ring
  simp_rw [e]
  rfl

lemma price_shift (p : Site n) (hd : 0<d) (ha : 0 ≤ a) (ht : 0 < t) (hy : 1 < y) :
    (y-1)*((∫ x,a * ∑ i,cos (x i) ∂(box n d a t .N).law) -
      (∫ x,a * ∑ i,cos (x i) ∂freeLaw p d (y*a))) ≤
        log (baseZ p d (y*a) t) - log (baseZ p d a t) := by
  unfold baseZ
  rw [log_div ((box _ _ _ _ _).Z_pos (grounded _ _ _ _ _ hd ht.le (Or.inr ht))).ne'
      (stripZ_strict p hd _).ne',
    log_div ((box _ _ _ _ _).Z_pos (grounded _ _ _ _ _ hd ht.le (Or.inr ht))).ne'
      (stripZ_strict p hd _).ne']
  linarith only [massive_price (n:=n) hd ht a y,free_price p hd ha hy]

end Debye.Mass
