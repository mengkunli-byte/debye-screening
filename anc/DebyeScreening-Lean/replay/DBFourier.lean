import DBTaylor
import DBMixed

/-! The full joint Fourier transform is the locally uniformly controlled
limit of polynomials in signed vertex smears, with one real probe factor. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye

variable {n m : ℕ}

def markAngle (b e : Fin m → ℝ) (w : Fin m → Weight) (a : Sample) :=
  ∑ i, (b i * (a.2 (w i)).re + e i * (a.2 (w i)).im)

def ampBound (b e : Fin m → ℝ) := 1 + ∑ i, (|b i| + |e i|)

lemma amp_pos (b e : Fin m → ℝ) : 0 < ampBound b e := by
  unfold ampBound
  positivity

theorem markAngle_le (b e : Fin m → ℝ) (w : Fin m → Weight) (a : Sample) :
    |markAngle b e w a| ≤ ampBound b e * totalMark w a := by
  unfold totalMark markAngle
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h : |b i| + |e i| ≤ ampBound b e := by
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact single_le_sum (f:=fun i => |b i|+|e i|) (fun _ _ => by positivity) (mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _))

theorem MarkPoly.markAngle (b e : Fin m → ℝ) (w : Fin m → Weight) :
    MarkPoly (fun a => Complex.I * (Debye.markAngle b e w a : ℂ)) := by
  apply scale
  simp only [Debye.markAngle,Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul]
  exact finite_sum univ fun i => ((re_entry (w i)).scale _).add ((im_entry (w i)).scale _)

theorem MarkPoly.truncated {P : Sample → ℂ} (hp : MarkPoly P) (k : ℕ) :
    MarkPoly (fun a => expTrunc k (P a)) := by
  simp only [expTrunc,div_eq_inv_mul]
  exact finite_sum _ fun i => (hp.pow i).scale _

def fullAngle (c : Fin n → ℝ) (f : Fin n → Test) (b e : Fin m → ℝ)
    (w : Fin m → Weight) (a : Sample) : ℂ :=
  realAngle c f a * phase (markAngle b e w a)

def approxAngle (c : Fin n → ℝ) (f : Fin n → Test) (b e : Fin m → ℝ)
    (w : Fin m → Weight) (k : ℕ) (a : Sample) : ℂ :=
  realAngle c f a * expTrunc k (Complex.I * (markAngle b e w a : ℂ))

lemma fullAngle_meas (c : Fin n → ℝ) (f : Fin n → Test) (b e : Fin m → ℝ)
    (w : Fin m → Weight) : Measurable (fullAngle c f b e w) :=
  (measurable_angle c f).mul
    (Complex.continuous_exp.measurable.comp (MarkPoly.markAngle b e w).measurable)

lemma fullAngle_int (μ : Law) [IsProbabilityMeasure μ] (c : Fin n → ℝ) (f : Fin n → Test)
    (b e : Fin m → ℝ) (w : Fin m → Weight) : Integrable (fullAngle c f b e w) μ := by
  apply (integrable_const (1:ℝ)).mono' (fullAngle_meas c f b e w).aestronglyMeasurable
  exact ae_of_all _ fun a => by simp [fullAngle, realAngle, Grid.phase_norm]

theorem integrated_remainder {μ : Law} [IsProbabilityMeasure μ] (he : HasVertexExp μ)
    (c : Fin n → ℝ) (f : Fin n → Test) (b e : Fin m → ℝ) (w : Fin m → Weight) (k : ℕ) :
    ‖(∫ a, fullAngle c f b e w a ∂μ) - (∫ a, approxAngle c f b e w k a ∂μ)‖ ≤
      (1/2:ℝ)^k * ∫ a, Real.exp ((2 * ampBound b e) * totalMark w a) ∂μ := by
  have ht := he.exp_total w (mul_pos zero_lt_two (amp_pos b e))
  have hi : Integrable (approxAngle c f b e w k) μ :=
    ((MarkPoly.markAngle b e w).truncated k).mixed c f he
  rw [← integral_sub (fullAngle_int μ c f b e w) hi,← integral_const_mul]
  apply norm_integral_le_of_norm_le (ht.const_mul _)
  filter_upwards with a
  simp only [fullAngle,approxAngle,realAngle,← mul_sub,norm_mul,Grid.phase_norm,one_mul]
  refine (expTrunc_error k _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (markAngle_le b e w a) zero_le_two

theorem MixedLimit.fourier {α : Type} {l : Filter α} {v : α → Law} {μ : Law} {b : Wall}
    [∀ i, IsProbabilityMeasure (v i)] [IsProbabilityMeasure μ]
    (h : MixedLimit l v μ b) (hv : ∀ i, HasVertexExp (v i)) (he : HasVertexExp μ)
    (hu : UniformVertexExp v l) (c : Fin n → ℝ) (f : Fin n → Test)
    (hf : b = .D ∨ ∀ i, neutral (f i)) (u e : Fin m → ℝ) (w : Fin m → Weight) :
    Tendsto (fun i => ∫ a, fullAngle c f u e w a ∂v i) l
      (𝓝 (∫ a, fullAngle c f u e w a ∂μ)) := by
  obtain ⟨C,hC⟩ := ExpMark.exp_total hu w _ (mul_pos zero_lt_two (amp_pos u e))
  refine triangular_limit (A:=C) (f:=fun k i => ∫ a, approxAngle c f u e w k a ∂v i)
    (x:=fun k => ∫ a, approxAngle c f u e w k a ∂μ)
    (fun k => h.poly hv he c f hf ((MarkPoly.markAngle u e w).truncated k))
    ?_ (integrated_remainder he c f u e w)
  intro k
  filter_upwards [hC] with i hi
  exact (integrated_remainder (hv i) c f u e w k).trans
    (mul_le_mul_of_nonneg_left hi.2 (by positivity))

end Debye
