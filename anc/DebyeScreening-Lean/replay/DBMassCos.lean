import DBMassTaylor
/-! Nonnegative Fourier moments and angular ordering for a massive shell. -/
open MeasureTheory Real Finset
noncomputable section
namespace Debye.Mass
open RealBox Grid
variable {n : ℕ} {d s t : ℝ} {a b : Heights n}

lemma one_field (j : Site n) (x : Heights n) :
    fieldSum (Pi.single j 1) x = x j := by
  simp [fieldSum,Pi.single_apply]

lemma cos_int (μ : Measure (Heights n)) [IsFiniteMeasure μ] (u : Heights n) :
    Integrable (fun x => cos (fieldSum u x)) μ := by
  apply (integrable_const (1:ℝ)).mono'
    (show Continuous (fun x => cos (fieldSum u x)) by unfold fieldSum;fun_prop).aestronglyMeasurable
  filter_upwards with x
  exact (Real.norm_eq_abs _).le.trans (abs_cos_le_one _)

lemma cos_order (hd : 0 < d) (hs : 0 < s) (hst : s ≤ t)
    (ha : 0 ≤ a) (hb : a ≤ b) (u : Heights n) :
    (∫ x,cos (fieldSum u x) ∂(tuned d s a).law) ≤
      ∫ x,cos (fieldSum u x) ∂(tuned d t b).law := by
  have := (tuned d s a).prob (tuned_ground hd hs a)
  have := (tuned d t b).prob (tuned_ground hd (hs.trans_le hst) b)
  have h := loss_order hd hs hst ha hb u angle_ok
  simpa only [integral_sub (integrable_const _) (cos_int _ _),integral_const,
    probReal_univ,one_smul,sub_le_sub_iff_left] using h

lemma cos_nonneg (hd : 0 < d) (ht : 0 < t) (ha : 0 ≤ a) (u : Heights n) :
    0 ≤ ∫ x,cos (fieldSum u x) ∂(tuned d t a).law := by
  apply le_trans _ (cos_order hd ht le_rfl le_rfl ha u)
  have h := (tuned d t a).coef_zero 0 (RealBox.source u) 0 (tuned_ground hd ht a)
  have e : (tuned d t a).bare = tuned d t (0 : Heights n) := rfl
  simp only [coef,coeffTest,e,pow_zero,one_mul,source_apply,add_zero,cos_zero,mul_one] at h
  exact (exp_pos _).le.trans_eq h.symm

lemma moment_int (μ : Measure (Heights n)) [IsFiniteMeasure μ] (C : RealBox (Site n))
    (k : ℕ) (u : Heights n) :
    Integrable (fun x => cos (fieldSum u x) * C.phaseSum x ^ k) μ := by
  apply (integrable_const (C.budget^k)).mono'
    (show Continuous (fun x => cos (fieldSum u x) * C.phaseSum x ^ k) by
      unfold phaseSum fieldSum;fun_prop).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)).trans
    (pow_le_pow_left₀ (abs_nonneg _) (C.phase_abs _) k)

lemma moment_nonneg (hd : 0 < d) (ht : 0 < t) (ha : 0 ≤ a)
    (C : RealBox (Site n)) (hc : 0 ≤ C.activity) (k : ℕ) (u : Heights n) :
    0 ≤ ∫ x,cos (fieldSum u x) * C.phaseSum x ^ k ∂(tuned d t a).law := by
  induction k generalizing u with
  | zero => simpa using cos_nonneg hd ht ha u
  | succ k ih =>
    have := (tuned d t a).prob (tuned_ground hd ht a)
    let f (v : Heights n) (x : Heights n) := cos (fieldSum v x)*C.phaseSum x^k
    have fi (v : Heights n) : Integrable (f v) (tuned d t a).law := moment_int _ _ _ _
    let e (i : Site n) := (Pi.single i 1 : Heights n)
    have he (x : Heights n) : cos (fieldSum u x) * C.phaseSum x ^ (k+1) =
        ∑ i,C.activity i/2 * (f (u-e i) x + f (u+e i) x) := by
      rw [pow_succ,← mul_assoc]
      conv_lhs => arg 2;rw [phaseSum]
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      have hm : fieldSum (u-e i) x = fieldSum u x - x i := by
        rw [←one_field i x];simp only [e,fieldSum,Pi.sub_apply,sub_mul,sum_sub_distrib]
      have hp : fieldSum (u+e i) x = fieldSum u x + x i := by
        rw [←one_field i x];simp only [e,fieldSum,Pi.add_apply,add_mul,sum_add_distrib]
      dsimp only [f]
      rw [hm,hp,←add_mul,←Real.two_mul_cos_mul_cos]
      ring
    simp_rw [he]
    have hh (i : Site n) (_ : i ∈ univ) : Integrable (fun x => C.activity i/2 * (f (u-e i) x + f (u+e i) x)) (tuned d t a).law := ((fi _).add (fi _)).const_mul _
    rw [integral_finsetSum _ hh]
    apply sum_nonneg
    intro i _
    rw [integral_const_mul,integral_add (fi _) (fi _)]
    exact mul_nonneg (div_nonneg (hc i) (by norm_num)) (add_nonneg (ih _) (ih _))

end Debye.Mass
