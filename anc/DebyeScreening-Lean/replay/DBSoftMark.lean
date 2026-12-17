import DBRatioHardCov
import DBMassPairs

/-!
# Hard Dirichlet pins decrease any continuous radial increasing test

The auxiliary mark is conditionally averaged before taking the real
boundary to zero. This avoids any continuity assertion for an indicator
whose level set could have positive mass in the pinned law.
-/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι)

def markMean (F : Mark ι → ℝ) (x : ι → ℝ) :=
  ∑ S ∈ B.bonds.powerset, B.bondProb S x * F (radialMark (x,S))

structure SoftTest (F : Mark ι → ℝ) : Prop where
  meas : Measurable F
  bound : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1
  rise : Monotone F
  cont : ∀ S, Continuous (fun x => F (radialMark (x,S)))

variable {F : Mark ι → ℝ}

omit [Fintype ι] in
lemma SoftTest.abs (h : SoftTest F) (ω) : |F ω| ≤ 1 := by
  rw [abs_of_nonneg (h.bound ω).1]
  exact (h.bound ω).2

omit [Fintype ι] in
lemma markMean_cont (hf : SoftTest F) : Continuous (B.markMean F) :=
  continuous_finsetSum _ fun S _ => (B.bondProb_cont S).mul (hf.cont S)

omit [Fintype ι] in
lemma markMean_bound (h : B.Grounded) (hf : SoftTest F) (x : ι → ℝ) :
    0 ≤ B.markMean F x ∧ B.markMean F x ≤ 1 := by
  refine ⟨sum_nonneg fun S _ => mul_nonneg (B.bondProb_pos S h x) (hf.bound _).1,?_⟩
  apply le_trans _ (B.bondProd x).le
  exact sum_le_sum fun S _ => mul_le_of_le_one_right (B.bondProb_pos S h x) (hf.bound _).2

lemma markMean_weight (h : B.Grounded) (hf : SoftTest F) {L : (ι → ℝ) → ℝ}
    (hl : Measurable L) (hb : ∀ x,|L x| ≤ 1) :
    (∫ ω,F ω * L ω.1 ∂B.absolute) = ∫ x, B.markMean F x * L |x| ∂B.law := by
  let f := fun ω : Mark ι => F ω * L ω.1
  have hm : Measurable f := hf.meas.mul (hl.comp measurable_fst)
  rw [absolute,integral_map radialMark_meas.aemeasurable hm.aestronglyMeasurable]
  have hp ω : |(f ∘ radialMark) ω| ≤ 1 := by
    rw [Function.comp_apply]
    unfold f
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hf.abs _)
  refine Eq.trans (B.marked_integral h (hm.comp radialMark_meas) hp) ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [markMean]
  rw [sum_mul]
  exact sum_congr rfl fun S _ => (mul_assoc (B.bondProb S x) (F (radialMark (x,S))) (L |x|)).symm

lemma markMean_down (h : B.Grounded) (hf : SoftTest F)
    {L : (ι → ℝ) → ℝ} (hl : Measurable L) (hb : ∀ x,|L x| ≤ 1) (ha : Antitone L) :
    (∫ x, B.markMean F x * L |x| ∂B.law) ≤
      (∫ ω,F ω ∂B.absolute)*(∫ x,L |x| ∂B.law) := by
  have := B.absolute_prob h
  have ht : Measurable (fun ω : Mark ι => L ω.1) := hl.comp measurable_fst
  have hi : Integrable (fun ω : Mark ι => L ω.1) B.absolute :=
    (integrable_const (1:ℝ)).mono' ht.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  have hF : Integrable F B.absolute :=
    (integrable_const (1:ℝ)).mono' hf.meas.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hf.abs _)
  have hn := B.absolute_assoc h F (fun ω => -L ω.1)
    hf.rise (fun _ _ hw => neg_le_neg (ha hw.1)) hF hi.neg
    (bounded_product hF ht.neg (fun ω => by rw [abs_neg]; exact hb _))
  simp only [covar,mul_neg,integral_neg] at hn
  rw [B.markMean_weight h hf hl hb,B.absolute_fst h L hl] at hn
  linarith only [hn]

theorem pinned_mark_le (I : ι → Prop) (h : B.Grounded) (hf : SoftTest F) :
    (∫ u,B.markMean F (join I u 0) ∂B.pinned I) ≤ ∫ ω,F ω ∂B.absolute := by
  have := B.prob h
  let c := ∫ ω,F ω ∂B.absolute
  let f (x : ι → ℝ) := B.markMean F x - c
  let W (x : ι → ℝ) := B.weight x * f x
  have hc : Continuous W := B.weight_cont.mul ((B.markMean_cont hf).sub continuous_const)
  have hf' (x) : |B.markMean F x| ≤ 1 := by
    rw [abs_of_nonneg (B.markMean_bound h hf x).1]
    exact (B.markMean_bound h hf x).2
  have hi : Integrable (B.markMean F) B.law :=
    (integrable_const (1:ℝ)).mono' (B.markMean_cont hf).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hf' x)
  obtain ⟨a,ha,hd⟩ := B.dominated_weight h
  let M (u : InPatch I) := (Real.exp B.budget * Real.exp (-a * sqnorm u)) * (1+|c|)
  have hM : Integrable M :=
    ((integrable_radial ha).const_mul (Real.exp B.budget)).mul_const _
  have hdom (u : InPatch I) (z : Exterior I) : |W (join I u z)| ≤ M u := by
    unfold W M f
    rw [abs_mul,abs_of_pos (B.weight_pos _)]
    apply mul_le_mul _ ((abs_sub _ _).trans (add_le_add_left (hf' _) _))
      (abs_nonneg _) (by positivity)
    apply (hd _).trans
    rw [join_sq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (sqnorm_nonneg _))
        (neg_nonpos.mpr ha.le))) (Real.exp_pos _).le
  have hcmp : (∫ u,W (join I u 0)) ≤ 0 := by
    apply collapse_free I W hc (B.law_weight_int h (hi.sub (integrable_const c))) ⟨M,hM,hdom⟩
    intro L hl hl' ha'
    have hlm : Measurable (fun x : ι → ℝ => L |x|) :=
      hl.comp (Measurable.of_eval fun k => continuous_abs.measurable.comp (measurable_pi_apply k))
    have hu : Integrable (fun x : ι → ℝ => L |x|) B.law :=
      (integrable_const 1).mono' hlm.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hl' _)
    have hp : Integrable (fun x => B.markMean F x * L |x|) B.law :=
      bounded_product hi hlm (fun _ => hl' _)
    have h₀ : (∫ x,f x * L |x| ∂B.law) ≤ 0 := by
      simp only [f,sub_mul]
      rw [integral_sub hp (hu.const_mul _),integral_const_mul]
      exact sub_nonpos.mpr (B.markMean_down h hf hl hl' ha')
    rw [B.eval,div_le_iff₀ (B.Z_pos h),zero_mul] at h₀
    simpa only [W,mul_assoc] using h₀
  have hWi : Integrable (fun u => W (join I u 0)) :=
    hM.mono' (hc.comp (join_cont I 0)).aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hdom u 0)
  have he (u : InPatch I) : B.slice I 0 u * B.markMean F (join I u 0) =
      W (join I u 0) + B.slice I 0 u * c := by
    unfold W f slice
    ring
  rw [B.pinned_eval,div_le_iff₀ (B.slice_pos I h 0)]
  simp_rw [he]
  rw [integral_add hWi ((B.slice_int I h 0).mul_const _),integral_mul_const]
  change _ ≤ c * _
  linarith only [hcmp]

end Debye.RealBox
