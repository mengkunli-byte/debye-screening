import DBRatioBox

/-! Integrability, normalization and FKG for the genuine continuous lattice field. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.RealBox

variable {ι : Type*} [Fintype ι] (B : RealBox ι)

lemma weight_pos (x : ι → ℝ) : 0 < B.weight x := Real.exp_pos _
lemma weight_nonneg : 0 ≤ B.weight := fun x => (B.weight_pos x).le

def budget : ℝ := ∑ i, |B.activity i|

theorem phaseSum_le (x : ι → ℝ) : B.phaseSum x ≤ B.budget := by
  apply sum_le_sum
  intro i _
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))

theorem integrable_radial {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ι → ℝ => Real.exp (-c * sqnorm x)) volume := by
  simp only [sqnorm, Finset.mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod_dep (E := fun _ : ι => ℝ)
    (μ := fun _ => volume) (f := fun _ x => Real.exp (-c * x^2))
    (fun _ => integrable_exp_neg_mul_sq hc)

lemma dominated_weight (h : B.Grounded) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, B.weight x ≤
        Real.exp B.budget * Real.exp (-c * sqnorm x) := by
  obtain ⟨a, ha, hq⟩ := B.coercive h
  refine ⟨a/2, by positivity, fun x => ?_⟩
  rw [weight, ← Real.exp_add, Real.exp_le_exp]
  linarith only [B.phaseSum_le x, hq x]

theorem weight_int (h : B.Grounded) : Integrable B.weight volume := by
  obtain ⟨c, hc, hdom⟩ := B.dominated_weight h
  apply ((integrable_radial hc).const_mul (Real.exp B.budget)).mono'
    B.weight_cont.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (B.weight_pos x)]
  exact hdom x

theorem Z_pos (h : B.Grounded) : 0 < B.Z := by
  apply (integral_pos_iff_support_of_nonneg B.weight_nonneg (B.weight_int h)).mpr
  rw [show Function.support B.weight = Set.univ from
    Set.eq_univ_of_forall fun x => (B.weight_pos x).ne']
  exact MeasureTheory.Measure.measure_univ_pos.mpr (NeZero.ne volume)

theorem prob (h : B.Grounded) : IsProbabilityMeasure B.law :=
  tilt_prob B.weight_nonneg (B.weight_int h) (B.Z_pos h)

theorem eval (F : (ι → ℝ) → ℝ) :
    (∫ x, F x ∂B.law) = (∫ x, B.weight x * F x) / B.Z :=
  tilt_eval B.weight_nonneg B.weight_cont.aemeasurable F

theorem assoc (h : B.Grounded) : PosAssoc B.law :=
  (four_real ι).tilt_assoc B.weight_nonneg (B.weight_int h) (B.Z_pos h)
    (B.lattice_weight h.1.le)

theorem second_int (h : B.Grounded) (i : ι) :
    Integrable (fun x => B.weight x * (x i)^2) volume := by
  obtain ⟨c, hc, hdom⟩ := B.dominated_weight h
  have ha : 0 < c/2 := by positivity
  apply ((integrable_radial ha).const_mul (Real.exp B.budget / (c/2))).mono'
  · apply Continuous.aestronglyMeasurable
    exact B.weight_cont.mul ((continuous_apply i).pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (B.weight_pos _).le (sq_nonneg _))]
  have ht : (c/2) * (x i)^2 ≤ Real.exp ((c/2) * sqnorm x) := by
    have hm := mul_le_mul_of_nonneg_left (sqnorm_ge x i) ha.le
    linarith only [hm, Real.add_one_le_exp ((c/2)*sqnorm x)]
  apply (mul_le_mul_of_nonneg_right (hdom x) (sq_nonneg _)).trans
  apply le_of_mul_le_mul_left _ ha
  convert mul_le_mul_of_nonneg_left ht
    (mul_nonneg (Real.exp_pos B.budget).le (Real.exp_pos (-c*sqnorm x)).le) using 1
  · ring
  · rw [mul_assoc (Real.exp B.budget), ← Real.exp_add,
      show -c * sqnorm x + c / 2 * sqnorm x = -(c/2) * sqnorm x by ring]
    field_simp

theorem coord_L2 (h : B.Grounded) (i : ι) :
    MemLp (fun x : ι → ℝ => x i) 2 B.law := by
  refine (memLp_two_iff_integrable_sq (continuous_apply i).aestronglyMeasurable).mpr ?_
  have hp : 0 ≤ fun x => B.weight x / B.Z :=
    fun _ => div_nonneg (B.weight_pos _).le (B.Z_pos h).le
  apply (densityLaw_int hp (B.weight_cont.aemeasurable.div_const B.Z) _).mpr
  simp only [div_mul_eq_mul_div]
  exact (B.second_int h i).div_const B.Z

end Debye.RealBox

