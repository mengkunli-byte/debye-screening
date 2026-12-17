import DBMassSpot
/-! First-variation and uniform bounds under a local positive activity pulse. -/
open MeasureTheory Real Finset
noncomputable section
namespace Debye.Mass
open RealBox Grid
variable {n : ℕ} {d s t a b D L T η : ℝ} {w : Heights n}

lemma depth_int (μ : Measure (Heights n)) [IsFiniteMeasure μ] (a : ℝ) (w : Heights n) (b : ℝ) :
    Integrable (fun x => exp (b * (meter a w).phaseSum x)) μ := by
  apply (integrable_const (exp (|b| *(meter a w).budget))).mono'
    ((measurable_const.mul (meter_meas a w)).exp.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  refine exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left (phase_abs _ _) (abs_nonneg _)

lemma spot_int (μ : Measure (Heights n)) [IsFiniteMeasure μ] (a : ℝ) (i : Site n) :
    Integrable (fun x => a * cos (x i)) μ := by
  have hi := cos_int μ (Pi.single i 1)
  simp_rw [one_field] at hi
  exact hi.const_mul _

lemma note_int (μ : Measure (Heights n)) [IsFiniteMeasure μ] (a : ℝ) (w : Heights n)
    (b : ℝ) (i : Site n) :
    Integrable (fun x => a * cos (x i) * exp (b * (meter a w).phaseSum x)) μ := by
  have h := depth_int μ a w b
  apply (h.norm.const_mul |a|).mono'
    ((spot_int μ a i).aestronglyMeasurable.mul h.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply]
  rw [norm_mul,norm_mul,Real.norm_eq_abs a,Real.norm_eq_abs (cos _)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (abs_nonneg _) (abs_cos_le_one _)) (norm_nonneg _)

lemma tab_eq (μ : Measure (Heights n)) [IsFiniteMeasure μ] (a : ℝ) (w : Heights n) :
    tab μ a w = ∑ i, w i * spot μ a i := by
  have he (x : Heights n) : (meter a w).phaseSum x = ∑ i, w i * (a * cos (x i)) := by
    simp only [meter,tuned,phaseSum,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl (fun i _ => by ring)
  rw [tab]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (spot_int μ a i).const_mul (w i))]
  simp only [spot,integral_const_mul]

lemma pulse_weight (μ : Measure (Heights n)) [IsProbabilityMeasure μ] (a b : ℝ) (w : Heights n) :
    depth μ a w b ≤ 1 + b * ∑ i,w i * note μ a w b i := by
  let f (x : Heights n) := exp (b * (meter a w).phaseSum x)
  let g (x : Heights n) := ∑ i, w i * (a * cos (x i) * f x)
  have hi (i : Site n) (_ : i ∈ univ) :
      Integrable (fun x => w i * (a * cos (x i) * f x)) μ :=
    (note_int μ a w b i).const_mul _
  have hg : Integrable g μ := integrable_finsetSum _ hi
  have he : (∫ x,g x ∂μ) = ∑ i,w i * note μ a w b i := by
    unfold g
    rw [integral_finsetSum _ hi]
    exact sum_congr rfl (fun i _ => integral_const_mul _ _)
  rw [← he,← integral_const_mul]
  have h1 : (1:ℝ) = ∫ _ : Heights n,(1:ℝ) ∂μ := by simp
  conv_rhs => arg 1;rw [h1]
  rw [← integral_add (integrable_const _) (hg.const_mul b)]
  apply integral_mono (depth_int μ a w b) ((integrable_const _).add (hg.const_mul b))
  intro x
  have heq : g x = (meter a w).phaseSum x * f x := by
    simp only [g,meter,tuned,phaseSum,Pi.smul_apply,smul_eq_mul,sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  change f x ≤ 1 + b*g x
  rw [heq]
  have hx := mul_le_mul_of_nonneg_right
    (add_one_le_exp (-(b * (meter a w).phaseSum x))) (show 0 ≤ f x from (exp_pos _).le)
  rw [show exp (-(b*(meter a w).phaseSum x)) * f x=1 by
    unfold f;rw [←exp_add,neg_add_cancel,exp_zero]] at hx
  linarith only [hx]

lemma depth_cap (hd : 0 < d) (hs : 0 < s) (hst : s ≤ t) (ha : 0 ≤ a)
    (hD : 0 ≤ D) (hc : Stamp n d a t D) (hw : 0 ≤ w) (hw' : ∀ i,w i ≤ 1)
    (hL : ∑ i,w i ≤ L) (hT : 0 < T) (ht' : T ≤ 1) (htd : T*L*D ≤ 1/2) :
    depth (box n d a s .N).law a w T ≤ 2 := by
  let μ := (box n d a s .N).law
  have hi : IsProbabilityMeasure μ := prob _ (tuned_ground hd hs (fun _ => a : Heights n))
  have h := pulse_weight μ a T w
  have hp : 0 < depth μ a w T := depth_pos hd hs a T w
  obtain ⟨h₁,h₂⟩ := profile_cap ha hw hw' (show |T| ≤ 1 from (abs_of_pos hT).le.trans ht')
  have hh : ∑ i,w i*note μ a w T i ≤ L * (depth μ a w T * D) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hL (mul_nonneg hp.le hD))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    rw [note_eq hd hs a T w i]
    exact mul_le_mul_of_nonneg_left (hc.cap hd hs hst ha h₁ h₂ i) hp.le
  change depth μ a w T ≤ 2
  linarith only [h,mul_le_mul_of_nonneg_left hh hT.le,mul_le_mul_of_nonneg_right htd hp.le]

end Debye.Mass

