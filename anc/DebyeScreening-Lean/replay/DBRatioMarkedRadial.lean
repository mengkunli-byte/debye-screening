import DBRatioLatticeBond
import DBRatioFold

/-!
# Positive association for magnitudes together with open edges

The transform is on the joint law already used for crossing events.
There is no need to assume conditional distributions at individual
values of continuously distributed magnitudes.
-/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox
open Spin
variable {ι : Type} [Fintype ι] (B : RealBox ι)

def radialMark (ω : Mark ι) : Mark ι := (|ω.1|,ω.2)

omit [Fintype ι] in
lemma radialMark_meas : Measurable (radialMark (ι:=ι)) :=
  (show Measurable (fun x : Mark ι => |x.1|) from Measurable.of_eval (fun i =>
      continuous_abs.measurable.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
    measurable_snd

def absolute := B.marked.map radialMark

lemma absolute_prob (h : B.Grounded) : IsProbabilityMeasure B.absolute := by
  have := B.marked_prob h
  exact Measure.isProbabilityMeasure_map_iff radialMark_meas.aemeasurable |>.mpr this

def baseField (F : Mark ι → ℝ) (x : ι → ℝ) :=
  ∑ S ∈ B.bonds.powerset, B.bondProb S x * F (x,S)

lemma marked_int (h : B.Grounded) {F : Mark ι → ℝ} (hi : Integrable F B.marked) :
    Integrable (B.baseField F) B.law ∧
      (∫ ω,F ω ∂B.marked) = ∫ x,B.baseField F x ∂B.law := by
  have ht := integrable_finsetSum_measure.mp hi
  have hS (S) (hs : S ∈ B.bonds.powerset) :
      Integrable (fun x => B.bondProb S x * F (x,S)) B.law := by
    have he := ht S hs
    rw [markedPart] at he
    exact (densityLaw_int (fun x => B.bondProb_pos S h x)
      (B.bondProb_cont S).aemeasurable (fun x => F (x,S))).mp
      ((integrable_map_measure he.aestronglyMeasurable (join_meas S).aemeasurable).mp he)
  refine ⟨integrable_finsetSum _ hS, ?_⟩
  unfold marked baseField
  rw [integral_finsetSum_measure ht,integral_finsetSum _ hS]
  refine sum_congr rfl fun S hs => ?_
  rw [markedPart,integral_map (join_meas S).aemeasurable (ht S hs).aestronglyMeasurable]
  exact densityLaw_eval (fun x => B.bondProb_pos S h x)
    (B.bondProb_cont S).aemeasurable (fun x => F (x,S))

def folded (F : Mark ι → ℝ) (x : ι → ℝ) := orient x * B.parcel F x

lemma fold_identity (F : Mark ι → ℝ) :
    (fun x => orient x * ∑ s : Signs ι, B.weight (spin s x) *
      B.baseField (F ∘ radialMark) (spin s x)) = B.folded F := by
  funext x
  by_cases h : 0 ≤ x
  · have he (s : Signs ι) : |spin s x| = x := by
      funext i
      change |Spin.val (s i) * x i| = _
      rw [abs_mul,val_abs,one_mul,abs_of_nonneg (h i)]
    rw [folded,parcel_eq]
    congr 1
    simp only [baseField, Function.comp_apply,radialMark,he, orbitBond,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun S _ => sum_congr rfl fun s _ => (mul_assoc _ _ _).symm
  simp only [folded, orient_cut h,zero_mul]

lemma folded_int (h : B.Grounded) {F : Mark ι → ℝ} (hi : Integrable F B.absolute) :
    Integrable (B.folded F) ∧
      (∫ x, B.folded F x) = B.Z * (∫ ω,F ω ∂B.absolute) := by
  have ht := (integrable_map_measure hi.aestronglyMeasurable
    radialMark_meas.aemeasurable).mp hi
  obtain ⟨h1,h2⟩ := B.marked_int h ht
  obtain ⟨h3,h4⟩ := Spin.fold_int (B.law_weight_int h h1)
  rw [← B.fold_identity F]
  refine ⟨h3,h4.trans ?_⟩
  have h5 : (∫ ω,F ω ∂B.absolute) = ∫ ω,(F ∘ radialMark) ω ∂B.marked :=
    integral_map radialMark_meas.aemeasurable hi.aestronglyMeasurable
  rw [h5,h2,B.eval,mul_div_cancel₀ _ (B.Z_pos h).ne']

lemma folded_nonneg (h : B.Grounded) {F : Mark ι → ℝ} (hp : 0 ≤ F) : 0 ≤ B.folded F :=
  fun x => mul_nonneg (orient_nn _) (B.parcel_nonneg h hp x)

lemma folded_cmp (h : B.Grounded) {F G : Mark ι → ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : Monotone F) (hg : Monotone G) (r t : ι → ℝ) :
    B.folded F r * B.folded G t ≤ B.folded (F*G) (r ⊔ t) * B.folded 1 (r ⊓ t) := by
  by_cases hr : 0 ≤ r
  · by_cases ht : 0 ≤ t
    · unfold folded
      rw [mul_mul_mul_comm,mul_mul_mul_comm (orient (r ⊔ t)),B.parcel_one,orient_pair]
      exact mul_le_mul_of_nonneg_left (B.parcel_sort h hr ht hF hG hf hg)
        (mul_nonneg (orient_nn _) (orient_nn _))
    rw [show B.folded G t = 0 by rw [folded,orient_cut ht,zero_mul],mul_zero]
    exact mul_nonneg (B.folded_nonneg h (fun x => mul_nonneg (hF x) (hG x)) _)
      (B.folded_nonneg h (fun _ => zero_le_one) _)
  rw [show B.folded F r = 0 by rw [folded,orient_cut hr,zero_mul],zero_mul]
  exact mul_nonneg (B.folded_nonneg h (fun x => mul_nonneg (hF x) (hG x)) _)
    (B.folded_nonneg h (fun _ => zero_le_one) _)

theorem absolute_cmp (h : B.Grounded) {F G : Mark ι → ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : Monotone F) (hg : Monotone G) (iF : Integrable F B.absolute)
    (iG : Integrable G B.absolute) (iFG : Integrable (F*G) B.absolute) :
    (∫ x,F x ∂B.absolute) * (∫ x,G x ∂B.absolute) ≤ ∫ x,(F*G) x ∂B.absolute := by
  have := B.absolute_prob h
  have h₀ := B.folded_int h (integrable_const (1:ℝ))
  have h₁ := B.folded_int h iF
  have h₂ := B.folded_int h iG
  have h₃ := B.folded_int h iFG
  have ht := four_real ι _ _ _ _ (B.folded_nonneg h hF) (B.folded_nonneg h hG)
    (B.folded_nonneg h (F:=F*G) (fun x => mul_nonneg (hF x) (hG x)))
    (B.folded_nonneg h (F:=1) (fun _ => zero_le_one))
    h₁.1 h₂.1 h₃.1 h₀.1 (B.folded_cmp h hF hG hf hg)
  rw [h₁.2,h₂.2,h₃.2] at ht
  have ht' : (∫ x,B.folded 1 x) = B.Z := by
    change (∫ x,B.folded (fun _ => 1) x) = _
    simpa using h₀.2
  rw [ht'] at ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (B.Z_pos h))
  convert ht using 1 <;> ring

end Debye.RealBox
