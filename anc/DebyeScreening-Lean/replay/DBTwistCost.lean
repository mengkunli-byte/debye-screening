import DBSourcePoly

/-! Entire exponential insertions. A fixed finite list of charges absorbs
both the exponential Taylor tail and an arbitrary vertex product. -/
open MeasureTheory Filter Topology Set Finset
open scoped ComplexConjugate
noncomputable section
namespace Debye
open Grid
namespace Twisting
variable {ι : Type} {l : Filter ι} {v : ι → Law} {μ : Law} {k : ℕ}
  (z : ℝ) (p m : Weight) (w : Fin k → Weight) (s : Fin k → Bool)

def major (a : Sample) :=
  Real.exp ((2*|z|+1) * totalMark (Fin.cons p (Fin.cons m w)) a)

lemma budget [∀ i, IsProbabilityMeasure (v i)] (hu : UniformVertexExp v l) :
    ExpMark.Budget v l (major z p m w) :=
  ExpMark.exp_total hu _ _ (by positivity)

lemma major_int [IsProbabilityMeasure μ] (he : HasVertexExp μ) :
    Integrable (major z p m w) μ :=
  he.exp_total _ (by positivity)

lemma major_bound (a : Sample) :
    Real.exp (2 * ‖twist z p m a‖) * ‖vertexProd s w a‖ ≤ major z p m w a := by
  refine (mul_le_mul_of_nonneg_left (vertexProd_abs s w a) (Real.exp_pos _).le).trans ?_
  have ht : ‖twist z p m a‖ ≤ |z|/2 * (‖a.2 p‖ + ‖a.2 m‖) := by
    rw [twist,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq
      (congrArg (‖a.2 p‖ + ·) (Complex.norm_conj _))) (by positivity)
  have hm : totalMark (Fin.cons p (Fin.cons m w)) a =
      ‖a.2 p‖ + (‖a.2 m‖ + totalMark w a) := by
    simp only [totalMark,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,absoluteMark]
  rw [←Real.exp_add,major,hm,Real.exp_le_exp]
  have := totalMark_nonneg w a
  nlinarith [norm_nonneg (a.2 p),norm_nonneg (a.2 m),mul_nonneg (abs_nonneg z) this,
    mul_nonneg (abs_nonneg z) (norm_nonneg (a.2 p)),
    mul_nonneg (abs_nonneg z) (norm_nonneg (a.2 m))]

def kernel (a : Sample) := Complex.exp (twist z p m a) * vertexProd s w a
def approx (n : ℕ) (a : Sample) := expTrunc n (twist z p m a) * vertexProd s w a

lemma approx_poly (n : ℕ) : MarkPoly (approx z p m w s n) :=
  ((twist_poly z p m).truncated n).mul (.basis _ _)

lemma kernel_int [IsProbabilityMeasure μ] (he : HasVertexExp μ) :
    Integrable (kernel z p m w s) μ := by
  refine (major_int z p m w he).mono' ((Complex.continuous_exp.measurable.comp
    (twist_poly z p m).measurable).mul (measurable_vertexProd s w)).aestronglyMeasurable
    (ae_of_all _ fun a => ?_)
  rw [kernel,norm_mul,Complex.norm_exp]
  exact (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (show (twist z p m a).re ≤ 2 * ‖twist z p m a‖ by linarith [Complex.re_le_norm (twist z p m a), norm_nonneg (twist z p m a)])) (norm_nonneg _)).trans (major_bound z p m w s a)

variable {A : Sample → ℂ}
lemma rem [IsProbabilityMeasure μ] (he : HasVertexExp μ)
    (hA : Measurable A) (ha : ∀ x, ‖A x‖ = 1) (n : ℕ) :
    ‖(∫ a, A a * kernel z p m w s a ∂μ) -
      (∫ a, A a * approx z p m w s n a ∂μ)‖ ≤ (1/2:ℝ)^n * ∫ a, major z p m w a ∂μ := by
  have hb : ∀ᵐ a ∂μ, ‖A a‖ ≤ 1 := ae_of_all _ fun a => (ha _).le
  rw [← integral_sub ((kernel_int z p m w s he).bdd_mul hA.aestronglyMeasurable hb)
    (((approx_poly z p m w s n).integrable he).bdd_mul hA.aestronglyMeasurable hb),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((major_int z p m w he).const_mul _)
    (ae_of_all _ (fun a => ?_))
  rw [←mul_sub,norm_mul,ha,one_mul,kernel,approx,←sub_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_right (expTrunc_error n _) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (major_bound z p m w s a) (by positivity)

theorem conv [IsProbabilityMeasure μ] (he : HasVertexExp μ)
    (hA : Measurable A) (ha : ∀ x, ‖A x‖ = 1) :
    Tendsto (fun n => ∫ a,A a * approx z p m w s n a ∂μ)
      atTop (𝓝 (∫ a,A a * kernel z p m w s a ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g:=fun n => (1/2:ℝ)^n * ∫ a, major z p m w a ∂μ) (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · rw [norm_sub_rev]
    exact rem z p m w s he hA ha n
  · simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ)<1)).mul_const (∫ a, major z p m w a ∂μ)
end Twisting
end Debye
