import DBActivityRisk
import DBShiftLift
open Finset MeasureTheory
noncomputable section
namespace Debye.RealBox

/-- A signed risk whose symmetrized two-copy kernel is a square. No smoothness
is required of the decision function in the integrated comparison. -/
structure Admissible (L : ℝ → ℝ) : Prop where
  meas : Measurable L
  bound : ∃ C : ℝ, ∀ x, |L x| ≤ C * (1+x^2)
  rank : ∃ f : ℝ → ℝ, ∀ x y, L (x+y)-L (x-y) = f x * f y

lemma square_ok : Admissible (fun x : ℝ => x^2) := by
  refine ⟨by fun_prop, ⟨1,fun x => ?_⟩, ⟨fun x => 2*x, fun x y => by ring⟩⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith

lemma angle_ok : Admissible (fun x => 1 - Real.cos x) := by
  refine ⟨by fun_prop, ⟨2,fun x => ?_⟩, ⟨fun x => Real.sqrt 2*Real.sin x, fun x y => ?_⟩⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    nlinarith [Real.neg_one_le_cos x]
  · rw [Real.cos_add,Real.cos_sub,mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring

lemma Admissible.int {L : ℝ → ℝ} (h : Admissible L) {X : Type} [MeasurableSpace X]
    {μ : Measure X} {w v : X → ℝ} (hw : Integrable w μ) (hw' : 0 ≤ w)
    (hv : Measurable v) (hi : Integrable (fun x => w x * (v x)^2) μ) :
    Integrable (fun x => w x * L (v x)) μ := by
  obtain ⟨C,hc⟩ := h.bound
  refine ((hw.add hi).const_mul C).mono'
    (hw.aestronglyMeasurable.mul (h.meas.comp hv).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw' x)]
  exact (mul_le_mul_of_nonneg_left (hc _) (hw' x)).trans_eq (by dsimp; ring)

variable {ι : Type} [Fintype ι] (B : RealBox ι) (a θ : ι → ℝ)
theorem loss_raw (h : B.Grounded) (ha : 0 ≤ a) (ha' : a ≤ B.activity)
    (u : ι → ℝ) (m : ℝ) {L : ℝ → ℝ} (hL : Admissible L) :
    (∫ x, B.attenuation a θ x) * (∫ x, L (fieldSum u x) ∂B.law) ≤
      ∫ x, B.attenuation a θ x * L (fieldSum u x - m) := by
  have hw : Measurable (fieldSum u) := by unfold fieldSum; fun_prop
  have ht := (B.attenuation_cont a θ).measurable
  have hv := B.weight_cont.measurable
  rw [B.eval,← mul_div_assoc, div_le_iff₀ (B.Z_pos h)]
  have hi : Integrable (fun x => B.weight x * (fieldSum u x)^2) volume := by
    simpa only [sub_zero] using B.raw_square h u 0
  refine (replica_real ι).cross (ht.mul (hL.meas.comp (hw.sub measurable_const))) ht
    hv (hv.mul (hL.meas.comp hw))
    (hL.int (B.atten_int a θ h) (fun x => (Real.exp_pos _).le)
      (hw.sub measurable_const) (B.atten_square a θ h u m))
    (B.atten_int a θ h) (B.weight_int h)
    (hL.int (B.weight_int h) (fun x => (B.weight_pos x).le) hw hi) ?_
  intro c
  obtain ⟨f,hf⟩ := hL.rank
  let V := fun x => fieldSum u x + (fieldSum u c - m)/2
  have hk := (B.attenuation_psd a θ ha ha' c).diag (fun x => f (V x))
  convert hk using 1
  funext v w
  have e1 : fieldSum u (c+v+w)-m = V v + V w := by
    simp only [V,fieldSum,Pi.add_apply,mul_add,sum_add_distrib]; ring
  have e2 : fieldSum u (v-w) = V v - V w := by
    simp only [V,fieldSum,Pi.sub_apply,mul_sub,sum_sub_distrib]; ring
  rw [e1,e2,← hf]
  ring
theorem loss_bare (h : B.Grounded) (ha : 0 ≤ a) (ha' : a ≤ B.activity)
    (u : ι → ℝ) (m : ℝ) {L : ℝ → ℝ} (hL : Admissible L) :
    (∫ x, sensor a θ x ∂B.bare.law) * (∫ x, L (fieldSum u x) ∂B.law) ≤
      ∫ x, sensor a θ x * L (fieldSum u x - m) ∂B.bare.law := by
  have he (x : ι → ℝ) : B.bare.weight x * sensor a θ x = B.attenuation a θ x := by
    rw [B.bare_weight,sensor, attenuation,← Real.exp_add]
    congr 1
    ring
  rw [B.bare.eval,B.bare.eval,div_mul_eq_mul_div, div_le_div_iff_of_pos_right
    (B.bare.Z_pos h)]
  simp only [← mul_assoc,he]
  exact B.loss_raw a θ h ha ha' u m hL


end Debye.RealBox

