import DBExpMark
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Turning on the activity after passing mixed moments
Absolute estimates at twice the intensity justify a single dominating
geometric series, even for varying laws. -/

open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.ExpTilt
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Ω → ℂ} {X : Ω → ℝ}

def cost (F : Ω → ℂ) (X : Ω → ℝ) (a : Ω) : ℝ :=
  Real.exp (2*|X a|) * ‖F a‖

def term (F : Ω → ℂ) (X : Ω → ℝ) (n : ℕ) (a : Ω) : ℂ :=
  ((X a)^n / (n.factorial:ℝ)) • F a

omit [MeasurableSpace Ω] in
lemma term_bound (n : ℕ) (a : Ω) :
    ‖term F X n a‖ ≤ (1/2:ℝ)^n * cost F X a := by
  rw [term, norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (show (0:ℝ) < n.factorial by positivity), cost, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := Real.pow_div_factorial_le_exp (2 * |X a|) (by positivity) n
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (1/2:ℝ)^n by positivity)
  convert h' using 1
  rw [← mul_div_assoc, ← mul_pow, show ((1:ℝ)/2)*(2*|X a|) = |X a| by ring]

lemma term_int (hF : Measurable F) (hX : Measurable X) (h : Integrable (cost F X) μ)
    (n : ℕ) : Integrable (term F X n) μ :=
  (h.const_mul ((1/2:ℝ)^n)).mono'
    (((hX.pow_const n).div_const (n.factorial:ℝ)).smul hF).aestronglyMeasurable
    (Eventually.of_forall (term_bound n))

lemma integral_norm_term (hF : Measurable F) (hX : Measurable X)
    (h : Integrable (cost F X) μ) (n : ℕ) :
    (∫ a, ‖term F X n a‖ ∂μ) ≤ (1/2:ℝ)^n * ∫ a, cost F X a ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono (term_int hF hX h n).norm (h.const_mul _) (term_bound n)

lemma tsum_terms (hF : Measurable F) (hX : Measurable X) (h : Integrable (cost F X) μ) :
    (∑' n, ∫ a, term F X n a ∂μ) = ∫ a, Real.exp (X a) • F a ∂μ := by
  have hg := (summable_geometric_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)).mul_right
      (∫ a, cost F X a ∂μ)
  have ht := Summable.of_nonneg_of_le
    (fun n => integral_nonneg (μ := μ) (fun a => norm_nonneg (term F X n a)))
    (integral_norm_term hF hX h) hg
  have he (a : Ω) : (∑' n, term F X n a) = Real.exp (X a) • F a := by
    rw [Real.exp_eq_exp_ℝ]
    exact ((NormedSpace.expSeries_div_hasSum_exp (X a)).smul_const (F a)).tsum_eq
  rw [integral_tsum_of_summable_integral_norm (term_int hF hX h) ht]
  simp_rw [he]

lemma integral_term (n : ℕ) :
    (∫ a, term F X n a ∂μ) =
      ((n.factorial:ℝ)⁻¹) • ∫ a, (X a)^n • F a ∂μ := by
  simp_rw [term, div_eq_inv_mul, ← smul_smul]
  rw [integral_smul]

variable {I : Type*} {ν : I → Measure Ω} {l : Filter I}

theorem limit (hF : Measurable F) (hX : Measurable X)
    (h : Integrable (cost F X) μ) {C : ℝ}
    (hs : ∀ᶠ i in l, Integrable (cost F X) (ν i) ∧
        (∫ a, cost F X a ∂ν i) ≤ C)
    (hm : ∀ n : ℕ, Tendsto (fun i => ∫ a, (X a)^n • F a ∂ν i) l
      (𝓝 (∫ a, (X a)^n • F a ∂μ))) :
    Tendsto (fun i => ∫ a, Real.exp (X a) • F a ∂ν i) l
      (𝓝 (∫ a, Real.exp (X a) • F a ∂μ)) := by
  have hg := (summable_geometric_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)).mul_right C
  have ht (n : ℕ) : Tendsto (fun i => ∫ a, term F X n a ∂ν i) l
      (𝓝 (∫ a, term F X n a ∂μ)) := by
    simp_rw [integral_term n]
    exact (hm n).const_smul _
  have hb : ∀ᶠ i in l, ∀ n : ℕ, ‖∫ a, term F X n a ∂ν i‖ ≤ (1/2:ℝ)^n * C := by
    filter_upwards [hs] with i hi n
    exact (norm_integral_le_integral_norm _).trans ((integral_norm_term hF hX hi.1 n).trans
      (mul_le_mul_of_nonneg_left hi.2 (by positivity)))
  rw [← tsum_terms hF hX h]
  exact (tendsto_tsum_of_dominated_convergence hg ht hb).congr'
    (hs.mono fun i hi => tsum_terms hF hX hi.1)

end Debye.ExpTilt

namespace Debye
variable {I : Type*} {ν : I → Law} {l : Filter I} {μ : Law}

def perturbVertex (z : ℝ) (w : Weight) (a : Sample) := z * (a.2 w).re

lemma perturbVertex_meas (z : ℝ) (w : Weight) : Measurable (perturbVertex z w) :=
  measurable_const.mul (Complex.continuous_re.measurable.comp
    ((measurable_pi_apply w).comp measurable_snd))

lemma perturbVertex_abs (z : ℝ) (w : Weight) (a : Sample) :
    |perturbVertex z w a| ≤ |z| * absoluteMark w a := by
  rw [perturbVertex, abs_mul]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)

lemma HasVertexExp.int_exp (h : HasVertexExp μ) (z : ℝ) (w : Weight) :
    Integrable (fun a => Real.exp (perturbVertex z w a)) μ := by
  refine (h w (|z|+1) (by positivity)).mono'
    (perturbVertex_meas z w).exp.aestronglyMeasurable ?_
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact ((le_abs_self _).trans (perturbVertex_abs _ _ _)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

lemma HasVertexExp.tilt [IsProbabilityMeasure μ] (h : HasVertexExp μ) (z : ℝ) (w : Weight) :
    HasVertexExp (μ.tilted (perturbVertex z w)) := by
  intro u t ht
  rw [integrable_tilted_iff (h.int_exp z w)]
  have hp := h.exp_pair (fun _ : Fin 1 => w) u (show 0 < |z|+1 by positivity) ht
  simp only [totalMark, Fin.sum_univ_one] at hp
  refine hp.mono' ((perturbVertex_meas z w).exp.smul
    ((measurable_const.mul (absoluteMark_meas u)).exp)).aestronglyMeasurable ?_
  filter_upwards with a
  simp only [smul_eq_mul, ← Real.exp_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_le_exp]
  exact add_le_add_left (((le_abs_self _).trans (perturbVertex_abs _ _ _)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))) _

theorem UniformVertexExp.tilt [∀ i, IsProbabilityMeasure (ν i)] (h : UniformVertexExp ν l)
    (z : ℝ) (w : Weight) {Z : ℝ} (hZ : 0 < Z)
    (hn : ∀ᶠ i in l, Integrable (fun a => Real.exp (perturbVertex z w a)) (ν i) ∧
      Z ≤ ∫ a, Real.exp (perturbVertex z w a) ∂ν i) :
    UniformVertexExp (fun i => (ν i).tilted (perturbVertex z w)) l := by
  intro u t ht
  obtain ⟨C,hC⟩ := ExpMark.exp_pair h (fun _ : Fin 1 => w) u
    (show 0 < |z|+1 by positivity) ht
  refine ⟨C / Z, ?_⟩
  filter_upwards [hC,hn] with i hi hn'
  simp only [totalMark, Fin.sum_univ_one] at hi
  let F (a : Sample) := Real.exp (perturbVertex z w a) * Real.exp (t * absoluteMark u a)
  have hm : Measurable F := (perturbVertex_meas z w).exp.mul
    (measurable_const.mul (absoluteMark_meas u)).exp
  have hb (a : Sample) :
      F a ≤ Real.exp ((|z|+1)*absoluteMark w a + t * absoluteMark u a) := by
    unfold F
    rw [← Real.exp_add, Real.exp_le_exp]
    exact add_le_add_left (((le_abs_self _).trans (perturbVertex_abs _ _ _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))) _
  have hpos (a : Sample) : 0 ≤ F a := by unfold F; positivity
  have hfi : Integrable F (ν i) :=
    hi.1.mono' hm.aestronglyMeasurable (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos _)]; exact hb _)
  refine ⟨(integrable_tilted_iff hn'.1 _).mpr hfi,?_⟩
  have hh : (∫ a, F a ∂ν i) ≤ C := (integral_mono hfi hi.1 hb).trans hi.2
  rw [integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  exact (div_le_div_of_nonneg_left (integral_nonneg hpos) hZ hn'.2).trans
    (div_le_div_of_nonneg_right hh hZ.le)

end Debye

