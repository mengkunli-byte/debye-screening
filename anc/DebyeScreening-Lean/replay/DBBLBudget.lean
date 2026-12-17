import DBBLIdentity
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ProbabilityTheory
namespace Debye.GBL
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsGaussian μ]

variable {ι : Type} [Fintype ι] {a : ι → E → ℝ}
    {b : ι → E → StrongDual ℝ E} {c : ℝ} {V : ι → Set E}

/-- Covariance bound on families of local linear functions. The localization
of each function is specified by directions on which it vanishes. -/
def Budget (μ : Measure E) (V : ι → Set E) (c : ℝ) := ∀ u : ι → StrongDual ℝ E,
  (∀ i, ∀ y ∈ V i, u i y = 0) →
  c * covarianceBilinDual μ (∑ i, u i) (∑ i, u i) ≤
    ∑ i, covarianceBilinDual μ (u i) (u i)

lemma evolve (h : Regular a b) (hz : ZeroMean μ) (hb : Budget μ V c)
    (hc : 0 < c) (hu : ∀ i x, ∀ y ∈ V i, b i x y = 0) :
    MonotoneOn (fun t => ∫ x,potential μ a c t x ∂μ) (Set.Icc 0 (Real.pi/2)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t =>
      c * (-Real.sin t) * ∫ x, ∑ i,term μ a b c t i x ∂μ)
    (convex_Icc _ _) (fun t _ => (derivative_identity h hz c t).continuousAt.continuousWithinAt)
    (fun t _ => (derivative_identity h hz c t).hasDerivWithinAt) ?_
  intro t ht
  obtain ⟨h0,h1⟩ := interior_subset ht
  have hp := Real.pi_pos
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hcos := Real.cos_nonneg_of_mem_Icc (x:=t) ⟨by linarith,h1⟩
  refine mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hc.le (neg_nonpos.mpr hsin)) ?_
  apply integral_nonpos
  intro x
  dsimp only [Pi.zero_apply]
  rw [term_sum]
  dsimp only
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hcos)
  apply sub_nonpos.mpr
  apply hb
  intro i y hy
  obtain ⟨M,hm⟩ := h.bound i
  unfold unit slope
  rw [_root_.smul_apply,ContinuousLinearMap.integral_apply (int_slope μ hm t x)]
  simp only [hu i _ y hy,integral_zero,smul_zero]

lemma log_BL (h : Regular a b) (hz : ZeroMean μ) (hb : Budget μ V c)
    (hc : 0 < c) (hu : ∀ i x, ∀ y ∈ V i, b i x y = 0) :
    (∫ x, Real.exp (c * ∑ i,Real.log (a i x)) ∂μ) ≤
      Real.exp (c * ∑ i,Real.log (∫ x,a i x ∂μ)) := by
  have hp := Real.pi_pos
  have he := evolve h hz hb hc hu
    (show (0:ℝ) ∈ Set.Icc 0 (Real.pi/2) from ⟨le_rfl,by linarith⟩)
    (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  simpa [potential,smooth,mix] using he

end Debye.GBL

