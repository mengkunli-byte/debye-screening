import DBPhaseGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Gaussian Hölder by two rotations. No density of a block vector and no inverse
of a covariance are needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ProbabilityTheory
namespace Debye.GBL
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mix (x y : E) (t : ℝ) := Real.cos t • x + Real.sin t • y
def vel (x y : E) (t : ℝ) := Real.cos t • y - Real.sin t • x

lemma turn_undo (x y : E) (t : ℝ) :
    mix (mix x y t) (vel x y t) (-t) = x ∧ vel (mix x y t) (vel x y t) (-t) = y := by
  simp only [mix,vel,Real.cos_neg,Real.sin_neg]
  constructor
  · calc
      _ = (Real.sin t ^ 2 + Real.cos t ^ 2) • x := by module
      _ = x := by rw [Real.sin_sq_add_cos_sq,one_smul]
  · calc
      _ = (Real.sin t ^ 2 + Real.cos t ^ 2) • y := by module
      _ = y := by rw [Real.sin_sq_add_cos_sq,one_smul]

lemma mix_d (x y : E) (t : ℝ) : HasDerivAt (mix x y) (vel x y t) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const y)
  convert h using 1
  · rfl
  unfold vel
  module

lemma vel_d (x y : E) (t : ℝ) : HasDerivAt (vel x y) (-mix x y t) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const y).sub ((Real.hasDerivAt_sin t).smul_const x)
  convert h using 1
  · rfl
  unfold mix
  module

lemma mix_bound (x y : E) (t : ℝ) : ‖mix x y t‖ ≤ ‖x‖+‖y‖ := by
  apply (norm_add_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))

lemma vel_bound (x y : E) (t : ℝ) : ‖vel x y t‖ ≤ ‖x‖+‖y‖ := by
  apply (norm_sub_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs]
  rw [add_comm ‖x‖]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _))

structure C1 (f : E → ℝ) (g : E → StrongDual ℝ E) (B : ℝ) : Prop where
  cont : Continuous f
  contD : Continuous g
  der : ∀ x, HasFDerivAt f (g x) x
  bd : ∀ x, ‖f x‖ ≤ B
  bdD : ∀ x, ‖g x‖ ≤ B
  pos : 0 < B

variable [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsGaussian μ]

def ZeroMean (μ : Measure E) := ∀ u : StrongDual ℝ E, (∫ x, u x ∂μ) = 0

lemma rotate_integral (h : ZeroMean μ) (t : ℝ) (f : E → E → ℝ)
    (hf : Continuous (fun p : E × E => f p.1 p.2)) :
    ∫ p, f (mix p.1 p.2 t) (vel p.1 p.2 t) ∂μ.prod μ =
    ∫ p, f p.1 p.2 ∂μ.prod μ := by
  have he := integral_map (μ:=μ.prod μ)
    (ContinuousLinearMap.rotation (E:=E) t).continuous.aemeasurable hf.aestronglyMeasurable
  rw [IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero h] at he
  simpa only [mix,vel,sub_eq_add_neg,ContinuousLinearMap.rotation_apply,neg_smul,
    add_comm (- (Real.sin t • _) : E)] using he.symm

def size (x y : E) := ‖x‖ + ‖y‖

lemma size_two (μ : Measure E) [IsGaussian μ] :
    MemLp (fun p => size p.1 p.2) 2 (μ.prod μ) :=
  ((show MemLp (fun p : E × E => p.1) 2 (μ.prod μ) from
    (IsGaussian.memLp_two_id (μ:=μ)).comp_measurePreserving measurePreserving_fst).norm).add
    ((IsGaussian.memLp_two_id (μ:=μ)).comp_measurePreserving
      (measurePreserving_snd (μ:=μ) (ν:=μ))).norm

variable {f : E → ℝ} {g : E → StrongDual ℝ E} {B : ℝ}

theorem stein (h : ZeroMean μ) (hf : C1 f g B) (u : StrongDual ℝ E) :
    (∫ x, u x * f x ∂μ) = ∫ p, u p.2 * g p.1 p.2 ∂μ.prod μ := by
  let F (t : ℝ) (p : E × E) := u (vel p.1 p.2 t) * f (mix p.1 p.2 t)
  let D (t : ℝ) (p : E × E) := u (-mix p.1 p.2 t) * f (mix p.1 p.2 t)
      + u (vel p.1 p.2 t) * g (mix p.1 p.2 t) (vel p.1 p.2 t)
  let M (p : E × E) := ‖u‖*B*(size p.1 p.2 + size p.1 p.2^2)
  have hp := hf.pos
  have hm : Integrable M (μ.prod μ) :=
    (((size_two μ).integrable (by norm_num)).add (size_two μ).integrable_sq).const_mul _
  have cf := hf.cont
  have cg := hf.contD
  have fc (t:ℝ) : Continuous (F t) := by unfold F mix vel; fun_prop
  have dc (t:ℝ) : Continuous (D t) := by unfold D mix vel; fun_prop
  have f0 (p : E × E) (t : ℝ) : ‖F t p‖ ≤ ‖u‖ * B * size p.1 p.2 := by
    unfold F
    rw [norm_mul]
    refine (mul_le_mul ((u.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (vel_bound p.1 p.2 t) (norm_nonneg _))) (hf.bd _) (norm_nonneg _) (by positivity)).trans ?_
    unfold size
    exact le_of_eq (by ring)
  have d0 (p : E × E) (t : ℝ) : ‖D t p‖ ≤ M p := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have h₁ := (u.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_neg _).le.trans (mix_bound p.1 p.2 t)) (norm_nonneg _))
    have h₂ := (u.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (vel_bound p.1 p.2 t) (norm_nonneg _))
    have h₃ := ((g (mix p.1 p.2 t)).le_opNorm _).trans
      (mul_le_mul (hf.bdD _) (vel_bound p.1 p.2 t) (norm_nonneg _) hp.le)
    refine (add_le_add (mul_le_mul h₁ (hf.bd _) (norm_nonneg _) (by positivity))
      (mul_le_mul h₂ h₃ (norm_nonneg _) (by positivity))).trans ?_
    unfold M size
    exact le_of_eq (by ring)

  have fg : Integrable (F 0) (μ.prod μ) :=
    (((size_two μ).integrable (by norm_num)).const_mul (‖u‖*B)).mono'
      (fc 0).aestronglyMeasurable (Eventually.of_forall fun p => f0 p 0)
  have hd : HasDerivAt (fun t => ∫ p,F t p ∂μ.prod μ) (∫ p,D 0 p ∂μ.prod μ) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=Set.univ)
      (F:=F) (F':=D) (x₀:=0) Filter.univ_mem
      (Eventually.of_forall fun t => (fc t).aestronglyMeasurable)
      fg (dc 0).aestronglyMeasurable (Eventually.of_forall fun p t _ => d0 p t)
      hm (Eventually.of_forall fun p t _ =>
        (u.hasFDerivAt.comp_hasDerivAt t (vel_d p.1 p.2 t)).mul
          ((hf.der _).comp_hasDerivAt t (mix_d p.1 p.2 t)))).2
  have hh (t:ℝ) : (∫ p,F t p ∂μ.prod μ) = ∫ p,u p.2 * f p.1 ∂μ.prod μ :=
    rotate_integral h t (fun a b => u b * f a) (by fun_prop)
  simp_rw [hh] at hd
  have he := hd.unique (hasDerivAt_const _ _)
  have hdi := hm.mono' (dc 0).aestronglyMeasurable (Eventually.of_forall fun p => d0 p 0)
  have hu : Integrable (fun p : E × E => u p.1 * f p.1) (μ.prod μ) := by
    apply (Integrable.comp_fst_iff (f:=fun x => u x * f x) (show μ ≠ 0 from NeZero.ne _)).2
    refine ((IsGaussian.integrable_dual μ u).norm.mul_const B).mono' (by fun_prop) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf.bd _) (norm_nonneg _)
  simp only [D,mix,vel,Real.sin_zero,Real.cos_zero,one_smul,zero_smul,add_zero,sub_zero,
    map_neg,neg_mul,neg_add_eq_sub] at he hdi
  have hx : Integrable (fun p : E × E => u p.2 * g p.1 p.2) (μ.prod μ) := by
    have hx := hdi.add hu
    change Integrable (fun p : E × E => u p.2 * g p.1 p.2 - u p.1 * f p.1 + u p.1 * f p.1)
      (μ.prod μ) at hx
    simpa only [sub_add_cancel] using hx
  rw [integral_sub hx hu,integral_fun_fst (fun x => u x * f x)] at he
  · simpa using (sub_eq_zero.mp he).symm

end Debye.GBL

