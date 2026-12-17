import DBPressureCost
import DBAnglePair
import DBTaylor
import DBUvProd

/-! Integrate the coupled characters exactly at one cutoff. -/
open MeasureTheory Set Finset
noncomputable section
namespace Debye.Press
open Grid Contour
variable {Ω Ψ Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ψ} {ρ : Measure Ξ} {q : Square} {d : ℝ}
    {X : Ω → Probe → ℝ} {Y : Ψ → Probe → ℝ} {T : Ξ → Plane → ℝ}
    {J : Ω → Plane → ℝ}

def wave (q : Square) (a c : ℝ) (J : Ω → Plane → ℝ) (ω : Ω) :=
  ∫ x in q.core a, c * Real.cos (J ω x)

lemma wave_meas (q : Square) (a c : ℝ) (hm : Measurable (Function.uncurry J)) :
    Measurable (wave q a c J) := by
  have := q.core_finite a
  exact (measurable_const.mul hm.cos).stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace Ω] in
lemma wave_bound (q : Square) (a c : ℝ) (J : Ω → Plane → ℝ) (ω : Ω) :
    ‖wave q a c J ω‖ ≤ (volume.restrict (q.core a)).real univ * ‖c‖ := by
  have := q.core_finite a
  unfold wave
  simpa only [integral_const,smul_eq_mul] using
    norm_integral_le_of_norm_le (μ:=volume.restrict (q.core a))
      (f:=fun x => c * Real.cos (J ω x)) (integrable_const ‖c‖)
      (ae_of_all _ fun x => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))

lemma wave_exp (μ : Measure Ω) [IsFiniteMeasure μ] (q : Square) (a c : ℝ)
    (hm : Measurable (Function.uncurry J)) :
    Integrable (fun ω => Real.exp (wave q a c J ω)) μ := by
  refine (integrable_const (Real.exp ((volume.restrict (q.core a)).real univ * ‖c‖))).mono'
    (wave_meas q a c hm).exp.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact (le_abs_self _).trans (wave_bound q a c J ω)

lemma series (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Square) (a c : ℝ)
    (hm : Measurable (Function.uncurry J)) :
    (∫ ω,Real.exp (wave q a c J ω) ∂μ) =
      ∑' n : ℕ,(∫ ω,(wave q a c J ω)^n ∂μ) / n.factorial := by
  let B := (volume.restrict (q.core a)).real univ * ‖c‖
  let t (n : ℕ) (ω : Ω) := (wave q a c J ω)^n/(n.factorial:ℝ)
  have ht (n) : Measurable (t n) := ((wave_meas q a c hm).pow_const n).div_const _
  have hb (n) (ω) : ‖t n ω‖ ≤ B^n/(n.factorial:ℝ) := by
    dsimp only [t]
    rw [norm_div,norm_pow,Real.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (wave_bound q a c J ω) n) (by positivity)
  have hi (n) : Integrable (t n) μ :=
    (integrable_const _).mono' (ht n).aestronglyMeasurable (ae_of_all _ (hb n))
  have hsum : Summable (fun n => ∫ ω, ‖t n ω‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      _ (exp_real_sum B).summable
    intro n
    simpa using integral_mono (hi n).norm (integrable_const _) (hb n)
  have he (ω) : Real.exp (wave q a c J ω) = ∑' n, t n ω :=
    (exp_real_sum _).tsum_eq.symm
  simp_rw [he]
  rw [←integral_tsum_of_summable_integral_norm hi hsum]
  simp only [t,integral_div]

lemma wave_integral (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Square) (a c : ℝ)
    (hm : Measurable (Function.uncurry J)) (k : ℕ) :
    (∫ ω,(wave q a c J ω)^k ∂μ) =
      ∫ y, (∫ ω, ∏ i, c * Real.cos (J ω (y i)) ∂μ) ∂cores q a k := by
  have := q.core_finite a
  have := cores_finite q a k
  let f (ω : Ω) (y : Fin k → Plane) := ∏ i, c * Real.cos (J ω (y i))
  have he (ω) : wave q a c J ω ^ k = ∫ y, f ω y ∂cores q a k := by
    rw [integral_fintype_prod_eq_prod (fun _ : Fin k => fun x => c * Real.cos (J ω x))]
    simp [wave]
  have hf : Measurable (Function.uncurry f) :=
    Finset.measurable_prod _ <| fun i _ => measurable_const.mul
      (hm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).cos
  have hi : Integrable (Function.uncurry f) (μ.prod (cores q a k)) := by
    refine (integrable_const (∏ _i : Fin k, ‖c‖)).mono'
      hf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry, f, norm_prod,norm_mul]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun _ _ =>
      mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  simp_rw [he]
  exact integral_integral_swap hi

lemma wave_product (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ)
    (hm : Measurable (Function.uncurry J)) {k : ℕ} (y : Fin k → Plane) :
    ((∫ ω, ∏ i, c * Real.cos (J ω (y i)) ∂μ : ℝ) : ℂ) =
      ∑ s : Fin k → Bool, ((c:ℂ)/2)^k *
        ∫ ω, phase (∑ i, charge (s i) * J ω (y i)) ∂μ := by
  have he (z : ℝ) : ((c * Real.cos z : ℝ) : ℂ) =
      ∑ b : Bool, ((c:ℂ)/2)*phase (charge b*z) := by
    rw [show c * Real.cos z = c/2*(2*Real.cos z) by ring,
      Complex.ofReal_mul,Angular.pair_cos]
    norm_num [Fintype.sum_bool,charge]
    ring
  have hv (ω : Ω) : ((∏ i, c * Real.cos (J ω (y i)) : ℝ) : ℂ) =
      ∑ s : Fin k → Bool, ((c:ℂ)/2)^k * phase (∑ i,charge (s i)*J ω (y i)) := by
    rw [Complex.ofReal_prod]
    simp only [he,Fintype.prod_sum,phase_sum,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fin]
  rw [← integral_complex_ofReal]
  simp_rw [hv]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  intro s _
  have hμ : Measurable (fun ω => ∑ i,charge (s i)*J ω (y i)) := by
    exact Finset.measurable_sum _ (fun _ _ =>
      measurable_const.mul (hm.comp (measurable_id.prodMk measurable_const)))
  refine Integrable.const_mul ((integrable_const (1:ℝ)).mono'
    ((show Continuous phase by unfold phase; fun_prop).measurable.comp hμ).aestronglyMeasurable
    (ae_of_all _ fun ω => (phase_norm _).le)) _

theorem wave_eq [IsProbabilityMeasure ρ] (hx : GaussianBox .D q d μ X)
    (hy : GaussianBox .N q d ν Y) (hm : Measurable (Function.uncurry T))
    (hc : Coupled q μ X ν Y ρ T) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (∫ ω,Real.exp (wave q a c (fun ω x => Y ω (.circle x a)) ω) ∂ν) =
      ∫ r, Real.exp (wave q a c (fun r x => X r.2 (.circle x a) +
        difference T r.1 x) r) ∂(ρ.prod ρ).prod μ := by
  have := hx.1
  have := hy.1
  let J := fun (r : (Ξ × Ξ) × Ω) x => X r.2 (.circle x a) + difference T r.1 x
  have hmJ : Measurable (Function.uncurry J) :=
    ((hx.2.2.1 a ha).comp (measurable_fst.snd.prodMk measurable_snd)).add
      ((diff_meas hm).comp (measurable_fst.fst.prodMk measurable_snd))
  let U := fun ω x => Y ω (.circle x a)
  have hmU : Measurable (Function.uncurry U) := hy.2.2.1 a ha
  rw [series ν q a c hmU,series _ q a c hmJ]
  refine tsum_congr fun k => congrArg (· / (k.factorial : ℝ)) ?_
  rw [wave_integral _ _ _ _ hmU,wave_integral _ _ _ _ hmJ]
  refine integral_congr_ae ?_
  filter_upwards [ae_cores q a k] with y hy
  apply Complex.ofReal_injective
  rw [wave_product _ _ hmU,wave_product _ _ hmJ]
  exact sum_congr rfl fun s _ => congrArg (_ * ·) (hc a ha k s y hy)

end Debye.Press
