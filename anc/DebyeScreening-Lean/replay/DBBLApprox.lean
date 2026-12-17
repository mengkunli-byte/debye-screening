import DBBLBudget
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ProbabilityTheory ContDiff
namespace Debye.GBL
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {ν : Measure H} [IsProbabilityMeasure ν]

omit [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] [BorelSpace H] [IsProbabilityMeasure ν] in
private lemma norm_square (z : Lp ℝ 2 ν) (g : H → ℝ) (h : ⇑z =ᵐ[ν] g) :
    (∫ x,g x ^2 ∂ν) = ‖z‖^2 := by
  rw [←real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp [hx,pow_two]

lemma positive_approx {f : H → ℝ} (hf : Integrable f ν) (hp : ∀ x, 0 ≤ f x) :
    ∃ g : ℕ → H → ℝ, (∀ n, HasCompactSupport (g n) ∧ ContDiff ℝ ∞ (g n) ∧ ∀ x, 0 ≤ g n x) ∧
      (∀ᵐ x ∂ν, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
      Tendsto (fun n => ∫ x,g n x ∂ν) atTop (𝓝 (∫ x,f x ∂ν)) := by
  have ha : MemLp (fun x => Real.sqrt (f x)) 2 ν := by
    rw [memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hf.1)]
    simp_rw [Real.sq_sqrt (hp _)]
    exact hf
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp
    (Lp.dense_hasCompactSupport_contDiff (F:=ℝ) (μ:=ν) (p:=2) (by simp) ha.toLp)
  choose a he hk hs using hz
  obtain ⟨m,hm,hl⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨fun n x => (a (m n) x)^2, ?_,?_,?_⟩
  · intro n
    refine ⟨?_, (hs _).pow 2,fun x => sq_nonneg _⟩
    simpa [pow_two,←Pi.mul_def] using ((hk (m n)).mul_left (f:=a (m n)))
  · filter_upwards [hl,ae_all_iff.mpr he,ha.coeFn_toLp] with x hx hx' hx''
    simpa only [hx' _,hx'',Real.sq_sqrt (hp x)] using hx.pow 2
  · have h0 : (∫ x,f x ∂ν) = ‖ha.toLp‖^2 := by
      simpa only [Real.sq_sqrt (hp _)] using norm_square ha.toLp _ ha.coeFn_toLp
    simp_rw [h0, norm_square (z _) _ (he _)]
    exact (ht.norm.pow 2).comp hm.tendsto_atTop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
lemma pull_C1 (T : E →L[ℝ] H) (r : ℝ) {a : H → ℝ}
    (hk : HasCompactSupport a) (hs : ContDiff ℝ ∞ a) :
    ∃ B, C1 (fun x => a (T x)+r) (fun x => (fderiv ℝ a (T x)).comp T) B := by
  have hd := hs.continuous_fderiv (by simp)
  obtain ⟨A,ha⟩ := hk.exists_bound_of_continuous hs.continuous
  obtain ⟨M,hm⟩ := (hk.fderiv ℝ).exists_bound_of_continuous hd
  have hM := (norm_nonneg _).trans (hm 0)
  have hA := (norm_nonneg _).trans (ha 0)
  refine ⟨1+A+‖r‖+M*‖T‖,(hs.continuous.comp T.continuous).add continuous_const,
    (hd.comp T.continuous).clm_comp continuous_const,?_,?_,?_,by positivity⟩
  · intro x
    exact (((hs.differentiable (by simp) (T x)).hasFDerivAt.comp x
      T.hasFDerivAt).add_const r)
  · intro x
    apply (norm_add_le _ _).trans
    linarith [ha (T x),mul_nonneg hM (norm_nonneg T)]
  · intro x
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    linarith [mul_le_mul_of_nonneg_right (hm (T x)) (norm_nonneg T),norm_nonneg r]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]

lemma pull_seq (T : E →L[ℝ] H) {f : H → ℝ} (hf : Integrable f (μ.map T))
    (hp : ∀ x, 0 ≤ f x) :
    ∃ (a : ℕ → E → ℝ) (b : ℕ → E → StrongDual ℝ E),
      (∀ n, ∃ B,C1 (a n) (b n) B) ∧
      (∀ n, ∃ r,0<r ∧ ∀ x,r≤a n x) ∧
      (∀ n x y,T y=0 → b n x y = 0) ∧
      (∀ᵐ x ∂μ,Tendsto (fun n => a n x) atTop (𝓝 (f (T x)))) ∧
      Tendsto (fun n => ∫ x,a n x ∂μ) atTop (𝓝 (∫ y,f y ∂μ.map T)) := by
  obtain ⟨g,hg,ha,hi⟩ := positive_approx hf hp
  let r (n:ℕ) : ℝ := 1/(n+1:ℝ)
  have hr (n:ℕ) : 0<r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n x => g n (T x) + r n, fun n x => (fderiv ℝ (g n) (T x)).comp T,
    fun n => pull_C1 T (r n) (hg n).1 (hg n).2.1,
    fun n => ⟨r n,hr n,fun x => le_add_of_nonneg_left ((hg n).2.2 _)⟩,
    fun n x y hy => by simp [hy],?_,?_⟩
  · filter_upwards [ae_of_ae_map T.continuous.aemeasurable ha] with x hx
    simpa only [add_zero] using hx.add ht
  · have he (n:ℕ) : (∫ x,g n (T x)+r n ∂μ) = (∫ y,g n y ∂μ.map T) + r n := by
      have hn := (hg n).2.1.continuous
      have hng : Integrable (fun x => g n (T x)) μ := (hn.integrable_of_hasCompactSupport (hg n).1).comp_measurable
        T.continuous.measurable
      rw [integral_add hng (integrable_const _),integral_map T.continuous.aemeasurable
        hn.aestronglyMeasurable]
      simp
    simp_rw [he]
    simpa only [add_zero] using hi.add ht

end Debye.GBL

