import DBBLRotate
import Mathlib.Probability.Moments.CovarianceBilinDual
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ProbabilityTheory
namespace Debye.GBL
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsGaussian μ]

variable {f a : E → ℝ} {g b : E → StrongDual ℝ E} {M N : ℝ}


lemma weighted (h : ZeroMean μ) (ha : C1 a b N) (u : StrongDual ℝ E) :
    (∫ x, u x * a x ∂μ) = ∫ x,covarianceBilinDual μ u (b x) ∂μ := by
  rw [stein h ha]
  simp_rw [covarianceBilinDual_apply IsGaussian.memLp_two_id,h _,sub_zero]
  apply integral_prod
  have hb := ha.contD
  have hw : Integrable (fun p : E × E => ‖p.2‖^2) (μ.prod μ) :=
    (IsGaussian.memLp_two_id (μ:=μ)).norm.integrable_sq.comp_snd μ
  refine (hw.const_mul (‖u‖*N)).mono' (by
    exact (show Continuous (fun p : E×E => u p.2 * b p.1 p.2) by fun_prop).aestronglyMeasurable) ?_
  filter_upwards with p
  have hn := ha.pos
  rw [norm_mul]
  refine (mul_le_mul (u.le_opNorm _)
    (((b p.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (ha.bdD p.1) (norm_nonneg _))) (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

omit [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
lemma affine (ha : C1 a b N) (z:E) (s:ℝ) (hs:|s|≤1) :
    C1 (fun x => a (z + s • x)) (fun x => s • b (z+s • x)) N := by
  have hc := ha.cont; have hb := ha.contD
  refine ⟨by fun_prop,by fun_prop,?_,fun _ => ha.bd _,?_,ha.pos⟩
  · intro x
    have hd := (((hasFDerivAt_id (𝕜:=ℝ) x).const_smul s).const_add z)
    have h := (ha.der _).comp x hd
    simp only [ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id] at h
    exact h
  · intro x
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (ha.bdD _)

def smooth (μ : Measure E) (f : E → ℝ) (t : ℝ) (x : E) :=
  ∫ y, f (mix x y t) ∂μ

def slope (μ : Measure E) (g : E → StrongDual ℝ E) (t : ℝ) (x : E) :=
  ∫ y, g (mix x y t) ∂μ

def dt (μ : Measure E) (g : E → StrongDual ℝ E) (t : ℝ) (x : E) :=
  ∫ y, g (mix x y t) (vel x y t) ∂μ

lemma mix_stein (h : ZeroMean μ) (ha : C1 a b N) (u : StrongDual ℝ E) (x : E) (t:ℝ) :
    (∫ y, u y * a (mix x y (-t)) ∂μ) =
      ∫ y, -Real.sin t * covarianceBilinDual μ u (b (mix x y (-t))) ∂μ := by
  unfold mix
  rw [weighted h (affine ha (Real.cos (-t) • x) (Real.sin (-t)) (Real.abs_sin_le_one _))]
  simp only [map_smul,smul_eq_mul,Real.sin_neg]


lemma pair_majorant (h : ZeroMean μ) (u v : StrongDual ℝ E) :
    ‖covarianceBilinDual μ u v‖ ≤ (∫ x, ‖x‖^2 ∂μ) * ‖u‖ * ‖v‖ := by
  rw [covarianceBilinDual_apply IsGaussian.memLp_two_id]
  simp only [h _, sub_zero,←integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((IsGaussian.memLp_two_id.norm.integrable_sq.mul_const _).mul_const _) ?_
  filter_upwards with x
  rw [norm_mul]
  refine (mul_le_mul (u.le_opNorm _) (v.le_opNorm _) (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

lemma mixed_product (h : ZeroMean μ) (ha : C1 a b N) (hf : C1 f g M) (t:ℝ) :
    (∫ p, g (mix p.1 p.2 t) (vel p.1 p.2 t) * a p.1 ∂μ.prod μ) =
      ∫ p,-Real.sin t * covarianceBilinDual μ (g (mix p.1 p.2 t)) (b p.1) ∂μ.prod μ := by
  have cg := hf.contD; have cb := ha.contD; have ca := ha.cont
  let F := fun x y => g x y * a (mix x y (-t))
  let G := fun x y => -Real.sin t * covarianceBilinDual μ (g x) (b (mix x y (-t)))
  have cf : Continuous (fun p : E × E => F p.1 p.2) := by unfold F mix; fun_prop
  have ch : Continuous (fun p : E × E => G p.1 p.2) := by unfold G mix; fun_prop
  have hp : 0 ≤ ∫ x, ‖x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have mp := hf.pos; have np := ha.pos
  have fi : Integrable (fun p : E × E => F p.1 p.2) (μ.prod μ) := by
    refine (((IsGaussian.integrable_id (μ:=μ)).norm.comp_snd μ).const_mul
      (M*N)).mono' cf.aestronglyMeasurable ?_
    filter_upwards with p
    change ‖g p.1 p.2 * a _‖ ≤ _ * ‖p.2‖
    rw [norm_mul]
    exact (mul_le_mul (((g p.1).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hf.bdD _) (norm_nonneg _))) (ha.bd _)
       (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have gi : Integrable (fun p : E × E => G p.1 p.2) (μ.prod μ) := by
    refine (integrable_const (‖-Real.sin t‖ * ((∫ x, ‖x‖^2 ∂μ) * M * N))).mono'
      ch.aestronglyMeasurable ?_
    filter_upwards with p
    unfold G
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((pair_majorant h _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hf.bdD _) hp) (ha.bdD _)
        (norm_nonneg _) (by positivity))) (norm_nonneg _)
  have hfg : (∫ p,F p.1 p.2 ∂μ.prod μ) = ∫ p,G p.1 p.2 ∂μ.prod μ := by
    rw [integral_prod _ fi,integral_prod _ gi]
    exact integral_congr_ae (Eventually.of_forall fun x => mix_stein h ha (g x) x t)
  rw [←rotate_integral h t F cf, ←rotate_integral h t G ch] at hfg
  simpa only [F,G,(turn_undo _ _ _).1] using hfg

omit [CompleteSpace E] in
lemma int_slope (μ : Measure E) [IsGaussian μ] (hf : C1 f g M) (t:ℝ) (x:E) :
    Integrable (fun y => g (mix x y t)) μ := by
  have cg := hf.contD
  refine (integrable_const M).mono' ?_ (Eventually.of_forall (fun _ => hf.bdD _))
  exact (show Continuous (fun y => g (mix x y t)) by unfold mix;fun_prop).aestronglyMeasurable

theorem dt_weak (h : ZeroMean μ) (ha : C1 a b N) (hf : C1 f g M) (t:ℝ) :
    (∫ x, a x * dt μ g t x ∂μ) =
      -Real.sin t * ∫ x, covarianceBilinDual μ (slope μ g t x) (b x) ∂μ := by
  have cg := hf.contD; have cb := ha.contD; have ca := ha.cont
  have hp : 0 ≤ ∫ x, ‖x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have mp := hf.pos; have np := ha.pos
  have he := mixed_product h ha hf t
  rw [integral_prod,integral_prod] at he
  · simp_rw [integral_mul_const,integral_const_mul] at he
    have hk (x:E) : covarianceBilinDual μ (slope μ g t x) (b x) =
        ∫ y,covarianceBilinDual μ (g (mix x y t)) (b x) ∂μ := by
      rw [covarianceBilinDual_comm,slope,←(covarianceBilinDual μ (b x)).integral_comp_comm
        (int_slope μ hf t x)]
      exact integral_congr_ae (Eventually.of_forall fun y => covarianceBilinDual_comm _ _)
    simp_rw [hk]
    rw [←he]
    simp only [dt,mul_comm]
  · refine (integrable_const (‖-Real.sin t‖ * ((∫ x, ‖x‖^2 ∂μ) * M * N))).mono'
      (by apply Continuous.aestronglyMeasurable; unfold mix; fun_prop) ?_
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((pair_majorant h _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hf.bdD _) hp) (ha.bdD _)
        (norm_nonneg _) (by positivity))) (norm_nonneg _)
  · refine (((size_two μ).integrable (by norm_num)).const_mul (M*N)).mono'
      (by apply Continuous.aestronglyMeasurable; unfold mix vel; fun_prop) ?_
    filter_upwards with p
    rw [norm_mul]
    refine (mul_le_mul (((g _).le_opNorm _).trans
      (mul_le_mul (hf.bdD _) (vel_bound _ _ _) (norm_nonneg _) mp.le)) (ha.bd _)
       (norm_nonneg _) (by positivity)).trans ?_
    unfold size
    exact le_of_eq (by ring)

end Debye.GBL

