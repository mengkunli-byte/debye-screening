import Mathlib.Algebra.QuadraticDiscriminant
import DBOSForm
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Debye.OS
variable {μ : Law} {F G : Functional}

/-- Translation symmetry for the reflection form at the level of
coordinate tests. This is an identity of integrals for the actual law. -/
theorem bracket_shift (hs : Stationary μ) (hf : Cylinder F) (hg : Cylinder G) (s t : ℝ) :
    bracket μ (F ∘ shift s) (G ∘ shift t) = bracket μ F (G ∘ shift (s+t)) := by
  let W : Screen → ℂ := fun y => conj (F (shift s (reflect y))) * G (shift t y)
  have hw : Measurable W :=
    (Complex.continuous_conj.measurable.comp
     (hf.measurable.comp ((measurable_shift s).comp measurable_reflect))).mul
      (hg.measurable.comp (measurable_shift t))
  have h1 := integral_map (μ := μ) (φ := fun a : Sample => shift s a.1)
    ((measurable_shift s).comp measurable_fst).aemeasurable hw.aestronglyMeasurable
  rw [hs s, integral_map measurable_fst.aemeasurable hw.aestronglyMeasurable] at h1
  refine h1.trans ?_
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  change conj (F (shift s (reflect (shift s a.1)))) * G (shift t (shift s a.1)) =
    conj (F (reflect a.1)) * G (shift (s+t) a.1)
  rw [flip_shift, ← shift_add,add_neg_cancel,shift_zero,← shift_add,add_comm t s]

variable [IsProbabilityMeasure μ]
theorem integrable_pair (μ : Law) [IsProbabilityMeasure μ] (hf : Cylinder F) (hg : Cylinder G) :
    Integrable (fun a : Sample => conj (F (reflect a.1)) * G a.1) μ := by
  obtain ⟨A,hA⟩ := hf.bdd
  obtain ⟨B,hB⟩ := hg.bdd
  refine (integrable_const (A*B)).mono' ?_ ?_
  · exact ((Complex.continuous_conj.measurable.comp
      (hf.measurable.comp (measurable_reflect.comp measurable_fst))).mul
       (hg.measurable.comp measurable_fst)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun a => ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA a.1))

theorem bracket_quad (μ : Law) [IsProbabilityMeasure μ] (hf : Cylinder F) (hg : Cylinder G) (z : ℝ) :
    let Y : Functional := fun y => F y - (z:ℂ) * G y
    bracket μ Y Y = bracket μ F F - z * bracket μ F G -
      (z * bracket μ G F - (z:ℂ)^2 * bracket μ G G) := by
  dsimp only
  unfold bracket
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (integrable_pair μ hf hf) ((integrable_pair μ hf hg).const_mul _),
      ← integral_sub ((integrable_pair μ hg hf).const_mul _) ((integrable_pair μ hg hg).const_mul _)]
  erw [← integral_sub ((integrable_pair μ hf hf).sub ((integrable_pair μ hf hg).const_mul (z:ℂ)))
        (((integrable_pair μ hg hf).const_mul (z:ℂ)).sub ((integrable_pair μ hg hg).const_mul ((z:ℂ)^2)))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  simp only [Pi.sub_apply,map_sub,map_mul,Complex.conj_ofReal]
  ring

omit [IsProbabilityMeasure μ] in
theorem norm_shift_eq_re (hp : RP μ) (hs : Stationary μ) (hf : Cylinder F) (t : ℝ) (ht : 0 ≤ t) :
    ‖bracket μ F (F ∘ shift t)‖ = (bracket μ F (F ∘ shift t)).re := by
  have hh := hp _ (hf.translated (t/2) (by positivity))
  rw [bracket_shift hs hf hf, add_halves] at hh
  let w := bracket μ F (F ∘ shift t)
  have he : ((w.re : ℝ) : ℂ) = w := Complex.ext (Complex.ofReal_re _) hh.2.symm
  exact (congrArg norm he.symm).trans (Complex.norm_of_nonneg hh.1)

theorem raw_midpoint (hp : RP μ) (hs : Stationary μ) (hf : Cylinder F)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖bracket μ F (F ∘ shift ((u+v)/2))‖^2 ≤
      ‖bracket μ F (F ∘ shift u)‖ * ‖bracket μ F (F ∘ shift v)‖ := by
  have h1 := hf.translated (u/2) (by positivity)
  have h2 := hf.translated (v/2) (by positivity)
  let b (t : ℝ) := (bracket μ F (F ∘ shift t)).re
  have h : ∀ r : ℝ, 0 ≤ b v * (r*r) + (-2*b ((u+v)/2)) * r + b u := by
    intro r
    have e := (hp _ (h1.sub_smul h2 r)).1
    rw [bracket_quad μ h1 h2 r, bracket_shift hs hf hf, bracket_shift hs hf hf,
      bracket_shift hs hf hf, bracket_shift hs hf hf, add_halves, add_halves,
      ← add_div, ← add_div, add_comm v u] at e
    simp only [pow_two,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_im,zero_mul,mul_zero,sub_zero,add_zero] at e
    unfold b
    linarith only [e]
  have hd := discrim_le_zero h
  rw [discrim] at hd
  rw [norm_shift_eq_re hp hs hf _ (by positivity), norm_shift_eq_re hp hs hf _ hu,
      norm_shift_eq_re hp hs hf _ hv]
  change (b ((u+v)/2)) ^ 2 ≤ b u * b v
  linarith only [hd]

/-- A common exponential rate for long-range centered cylinder expectations
implies the exact diagonal norm inequality, including at all short times. -/
theorem diagonal_of_RP (hp : RP μ) (hs : Stationary μ) (c : ℝ)
    (hb : ∀ F, Cylinder F → (∫ a, F a.1 ∂μ) = 0 → ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖bracket μ F (F ∘ shift t)‖ ≤ C * Real.exp (-c*t)) :
    ∀ F, Cylinder F → (∫ a, F a.1 ∂μ) = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖bracket μ F (F ∘ shift t)‖ ≤ ‖bracket μ F F‖ * Real.exp (-c*t) := by
  intro F hf hc t ht
  obtain ⟨C,hC⟩ := hb F hf hc
  have h := diagonal_gap (fun r => ‖bracket μ F (F ∘ shift r)‖)
    C c (fun _ _ => norm_nonneg _) (raw_midpoint hp hs hf) hC t ht
  have e : F ∘ shift 0 = F := funext fun x => congrArg F (shift_zero x)
  rwa [e] at h

/-- The same argument with rate zero proves contraction prior to completion. -/
theorem raw_contraction (hp : RP μ) (hs : Stationary μ) (hf : Cylinder F)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖bracket μ (F ∘ shift t) (F ∘ shift t)‖ ≤ ‖bracket μ F F‖ := by
  obtain ⟨C,hC⟩ := hf.bdd
  have hi (s : ℝ) (_hs : 0 ≤ s) :
      ‖bracket μ F (F ∘ shift s)‖ ≤ C*C * Real.exp (-0*s) := by
    simp only [bracket,neg_zero,zero_mul,Real.exp_zero,mul_one]
    have hh (a : Sample) : ‖conj (F (reflect a.1)) * (F ∘ shift s) a.1‖ ≤ C*C := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC a.1))
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hh)
  have h := diagonal_gap (fun r => ‖bracket μ F (F ∘ shift r)‖) (C*C) 0
    (fun _ _ => norm_nonneg _) (raw_midpoint hp hs hf) hi (t+t) (by positivity)
  have e : F ∘ shift 0 = F := funext fun x => congrArg F (shift_zero x)
  rw [bracket_shift hs hf hf]
  simpa only [e, neg_zero,zero_mul,Real.exp_zero,mul_one] using h

end Debye.OS
