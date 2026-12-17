import DBUvIntegral
/-! # The uniform Lᵖ estimate for signed cutoff correlation kernels
This is an estimate on the continuum Pi measure, without a hard core
between the integrated variables. It is uniform over all sign assignments. -/
open Filter Topology MeasureTheory Real Finset
noncomputable section
namespace Debye
open Grid Shell Onsager Contour
variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Probe → ℝ} {b : Wall} {Q : Square} {d ε p q : ℝ}

lemma GaussianBox.circ_meas (hg : GaussianBox b Q d μ X) (he : 0 < ε) (s : Fin k → Bool) :
    Measurable (fun r : Ω × (Fin k → Plane) => phase (∑ i, Grid.charge (s i) *
      X r.1 (.circle (r.2 i) ε))) := by
  apply (show Continuous phase by unfold phase; fun_prop).measurable.comp
  exact Finset.measurable_sum _ (fun i _ => measurable_const.mul
    ((hg.2.2.1 _ he).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))))

lemma GaussianBox.kernel_meas (hg : GaussianBox b Q d μ X) (he : 0 < ε) (s : Fin k → Bool) :
    Measurable (circleKernel μ X d ε s) := by
  have := hg.1
  exact (show Measurable (fun _ : Fin k → Plane => (ε^(-d))^k) from measurable_const).smul
    ((hg.circ_meas he s).stronglyMeasurable.integral_prod_left' (μ:=μ)).measurable

lemma GaussianBox.kernel_dom (hg : GaussianBox b Q d μ X) (he : 0 < ε) (s : Fin k → Bool)
    (y : Fin k → Plane) :
    ‖circleKernel μ X d ε s y‖ ≤ (ε^(-d))^k := by
  have := hg.1
  rw [circleKernel,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  apply (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) ?_).trans
  · simp
  · exact ae_of_all _ (fun _ => (phase_norm _).le)

lemma GaussianBox.kernel_int (hg : GaussianBox b Q d μ X) (he : 0 < ε)
    (s : Fin k → Bool) (hp : 0 ≤ p) :
    Integrable (fun y => ‖circleKernel μ X d ε s y‖^p) (cores Q ε k) := by
  have := cores_finite Q ε k
  exact (integrable_const (((ε^(-d))^k)^p)).mono'
    ((hg.kernel_meas he s).norm.pow_const p).aestronglyMeasurable
    (ae_of_all _ (fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hg.kernel_dom he s y) hp))

def uvCost (d q p : ℝ) (Q : Square) :=
  (2*Q.radius)^2 * (baseCost d Q.radius (loss d))^p * (rowCost q+1)^(d/q*p)

theorem GaussianBox.kernel_Lp (hg : GaussianBox b Q d μ X) (hd : 0 < d)
    (he : 0 < ε) (hr : ε ≤ Q.radius) (s : Fin k → Bool)
    (hp : 0 < p) (hq : d*p ≤ q) (hq1 : q < 1) :
    (∫ y, ‖circleKernel μ X d ε s y‖^p ∂cores Q ε k) ≤
      coeff (uvCost d q p Q) (d/q*p) k := by
  obtain ⟨a,n,h⟩ := choose_scale he hr
  have hq0 := lt_of_lt_of_le (by positivity : 0 < d*p) hq
  have hu : d/q*p ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hq0]; exact hq
  have ht : 0 ≤ baseCost d Q.radius (loss d) := by
    have := Q.pos; unfold baseCost; positivity
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs,uvCost]
  apply integrated h hq0 hq1 (by positivity) (by positivity) hu
  intro y hy x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (Real.rpow_le_rpow (norm_nonneg _) (circle_bound_all hg s h hx hy hd hq0) hp.le).trans
  have hm := positive_major x q
  rw [Real.mul_rpow (by positivity) (by positivity),Onsager.rpow_pow ht,
    Real.rpow_mul hm]
end Debye
