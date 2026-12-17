import DBRatioES

/-! The site observable equality, also against bounded radial weights. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι)
    (i j : ι) (S : Finset (ι × ι))

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma bounded_product {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Measurable g)
    (hm : ∀ x, |g x| ≤ 1) : Integrable (f*g) μ := by
  apply hf.mono (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (g _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (hm _)

end

lemma absolute_fst (h : B.Grounded) (L : (ι → ℝ) → ℝ) (hl : Measurable L) :
    (∫ ω,L ω.1 ∂B.absolute) = ∫ x,L |x| ∂B.law := by
  have ht : Measurable (fun x : ι → ℝ => L |x|) :=
    hl.comp (Measurable.of_eval (fun i => continuous_abs.measurable.comp (measurable_pi_apply i)))
  have hm : Measurable (fun ω : Mark ι => L ω.1) := hl.comp measurable_fst
  rw [absolute,integral_map radialMark_meas.aemeasurable hm.aestronglyMeasurable,
    ← B.marked_fst h,integral_map measurable_fst.aemeasurable ht.aestronglyMeasurable]
  rfl

lemma marked_edge (h : B.Grounded) (hs : S ∈ B.bonds.powerset)
    {L : (ι → ℝ) → ℝ} (hl : Measurable L) (hb : ∀ x,|L x| ≤ 1) :
    Integrable (fun x => B.bondProb S x * (x i * x j * L |x|)) B.law := by
  have ht := (B.coord_L2 h i).integrable_mul (B.coord_L2 h j)
  have hm : Measurable (fun x : ι → ℝ => L |x|) :=
    hl.comp (Measurable.of_eval (fun k => continuous_abs.measurable.comp (measurable_pi_apply k)))
  have hi := bounded_product ht hm (fun x => hb |x|)
  have hu := bounded_product hi (B.bondProb_cont S).measurable
    (fun x => by rw [abs_of_nonneg (B.bondProb_pos _ h _)]; exact B.bondProb_le S h hs _)
  rw [mul_comm] at hu
  exact hu

lemma marked_equal (h : B.Grounded) (hs : S ∈ B.bonds.powerset)
    {L : (ι → ℝ) → ℝ} (hl : Measurable L) (hb : ∀ x,|L x| ≤ 1) :
    (∫ x,B.bondProb S x * (observable i j (radialMark (x,S)) * L |x|) ∂B.law) =
    (∫ x,B.bondProb S x * (x i * x j * L |x|) ∂B.law) := by
  by_cases ht : contact i j S
  · apply integral_congr_ae
    filter_upwards with x
    by_cases ha : B.bondProb S x = 0
    · rw [ha,zero_mul,zero_mul]
    rw [observable_formula,abs_of_nonneg (B.contact_sign i j S ha ht),
      hit_mem (show S ∈ {s | contact i j s} from ht),mul_one]
  rw [B.weighted_zero i j S h hs ht L (B.marked_edge i j S h hs hl hb)]
  simp only [observable_formula,hit_out (show S ∉ {s | contact i j s} from ht),
    mul_zero,zero_mul,integral_zero]

theorem observable_eval (h : B.Grounded) {L : (ι → ℝ) → ℝ}
    (hl : Measurable L) (hb : ∀ x,|L x| ≤ 1) :
    (∫ ω,observable i j ω * L ω.1 ∂B.absolute) = ∫ x,x i * x j * L |x| ∂B.law := by
  let F (ω : Mark ι) := observable i j ω * L ω.1
  have hi : Integrable F B.absolute := bounded_product (B.observable_int i j h)
    (hl.comp measurable_fst) (fun ω => hb ω.1)
  have hm : Integrable (F ∘ radialMark) B.marked :=
    (integrable_map_measure hi.aestronglyMeasurable radialMark_meas.aemeasurable).mp hi
  have hf (S) (hs : S ∈ B.bonds.powerset) :
      Integrable (fun x => B.bondProb S x * F (radialMark (x,S))) B.law := by
    have hr := integrable_finsetSum_measure.mp hm S hs
    rw [markedPart] at hr
    exact (densityLaw_int (fun x => B.bondProb_pos S h x)
      (B.bondProb_cont S).aemeasurable (fun x => F (radialMark (x,S)))).mp
      (hr.comp_measurable (join_meas S))
  change (∫ ω,F ω ∂B.absolute) = _
  rw [absolute,integral_map radialMark_meas.aemeasurable hi.aestronglyMeasurable]
  change (∫ ω,(F ∘ radialMark) ω ∂B.marked) = _
  rw [(B.marked_int h hm).2]
  simp only [baseField,Function.comp_apply]
  have he (x : ι → ℝ) : x i * x j * L |x| =
      ∑ S ∈ B.bonds.powerset, B.bondProb S x * (x i * x j * L |x|) := by
    rw [←sum_mul,B.bondProd,one_mul]
  conv_rhs => arg 2; ext x; rw [he x]
  rw [integral_finsetSum _ hf,integral_finsetSum _ (fun S hs => B.marked_edge i j S h hs hl hb)]
  exact sum_congr rfl fun S hs => B.marked_equal i j S h hs hl hb

theorem radial_down (h : B.Grounded) {L : (ι → ℝ) → ℝ}
    (hl : Measurable L) (hb : ∀ x,|L x| ≤ 1) (ha : Antitone L) :
    (∫ x,x i * x j * L |x| ∂B.law) ≤ fieldCov B.law i j * ∫ x,L |x| ∂B.law := by
  have := B.absolute_prob h
  have ht : Measurable (fun ω : Mark ι => L ω.1) := hl.comp measurable_fst
  have hi : Integrable (fun ω : Mark ι => L ω.1) B.absolute :=
    (integrable_const (1:ℝ)).mono' ht.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω.1)
  have hn := B.absolute_assoc h (observable i j) (fun ω => -L ω.1)
    (observable_inc i j) (fun _ _ hw => neg_le_neg (ha hw.1))
    (B.observable_int i j h) hi.neg (bounded_product (B.observable_int i j h) ht.neg
      (fun ω => by rw [abs_neg]; exact hb ω.1))
  have he : (∫ ω,observable i j ω ∂B.absolute) = fieldCov B.law i j := by
    rw [B.fieldCov_eq]
    simpa using B.observable_eval i j h (L:=fun _ => 1) measurable_const (by simp)
  simp only [covar,mul_neg,integral_neg] at hn
  rw [he,B.observable_eval i j h hl hb,B.absolute_fst h L hl] at hn
  linarith only [hn]

end Debye.RealBox
