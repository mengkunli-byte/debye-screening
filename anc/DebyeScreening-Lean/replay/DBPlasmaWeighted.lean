import DBPlasmaConfig
import DBPlasmaVitali
import DBUvUniform

/-! Passage to the integrated ordered density for arbitrary bounded Borel
multipliers. The extra integrability exponent is bought by d < 1. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Plasma
open Grid Radial Contour Onsager

variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {Q : Square} {d ε : ℝ} {X : Ω → Probe → ℝ}

lemma mul_kernel (hg : GaussianBox .P Q d μ X) (he : 0 < ε) (s : Fin k → Bool)
    {g : (Fin k → Plane) → ℂ} {L p : ℝ} (hgm : Measurable g) (hL : ∀ y, ‖g y‖ ≤ L)
    (hp : 0 < p) :
    Integrable (fun y => g y * circleKernel μ X d ε s y) (cores Q ε k) ∧
    Integrable (fun y => ‖g y * circleKernel μ X d ε s y‖^p) (cores Q ε k) ∧
    (∫ y, ‖g y * circleKernel μ X d ε s y‖^p ∂cores Q ε k) ≤
      L^p * ∫ y, ‖circleKernel μ X d ε s y‖^p ∂cores Q ε k := by
  have := cores_finite Q ε k
  have hm := hgm.mul (hg.kernel_meas he s)
  have hk := hg.kernel_dom he s
  have hi : Integrable (fun y => g y * circleKernel μ X d ε s y) (cores Q ε k) := by
    refine (integrable_const (L * (ε^(-d))^k)).mono' hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by
      rw [norm_mul]
      exact mul_le_mul (hL y) (hk y) (norm_nonneg _) ((norm_nonneg _).trans (hL y))
  have hb (y) : ‖g y * circleKernel μ X d ε s y‖^p ≤ L^p * ‖circleKernel μ X d ε s y‖^p := by
    rw [norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hL _) hp.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hk' := (hg.kernel_int he s hp.le).const_mul (L^p)
  have hn : Integrable (fun y => ‖g y * circleKernel μ X d ε s y‖^p) (cores Q ε k) := by
    refine hk'.mono' (hm.norm.pow_const _).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hb y
  exact ⟨hi, hn, (integral_mono hn hk' hb).trans_eq (integral_const_mul _ _)⟩

theorem weighted (hg : GaussianBox .P Q d μ X) (hd : 0 < d) (hd1 : d < 1)
    (s : Fin k → Bool) (hs : ∑ i, charge (s i) = 0)
    {g : (Fin k → Plane) → ℂ} {L : ℝ} (hgm : Measurable g) (hL : ∀ y, ‖g y‖ ≤ L) :
    Integrable (fun y => g y * (gas d s y : ℂ)) (cores Q 0 k) ∧
    Tendsto (fun n => ∫ y, g y * circleKernel μ X d (eps Q n) s y ∂cores Q (eps Q n) k)
      atTop (𝓝 (∫ y, g y * (gas d s y : ℂ) ∂cores Q 0 k)) := by
  obtain ⟨q,hq,hq1⟩ := exists_between hd1
  let p := q/d
  have hp : 1 < p := (one_lt_div hd).mpr hq
  have hp0 := zero_lt_one.trans hp
  have hl : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hh : d*p ≤ q := le_of_eq (mul_div_cancel₀ _ hd.ne')
  let T (n : ℕ) := fun y => g y * circleKernel μ X d (eps Q n) s y
  let F (n : ℕ) := (dom Q (eps Q n) k).indicator (T n)
  let B := L^p * coeff (uvCost d q p Q) (d/q*p) k
  have := cores_finite Q 0 k
  have hm (n) : Measurable (F n) :=
    (hgm.mul (hg.kernel_meas (eps_pos Q n) s)).indicator (dom_meas _ _ _)
  have hF (n) : Integrable (F n) (cores Q 0 k) ∧
      Integrable (fun y => ‖F n y‖^p) (cores Q 0 k) ∧
      (∫ y, ‖F n y‖^p ∂cores Q 0 k) ≤ B := by
    obtain ⟨hi,hn,hb⟩ := mul_kernel hg (eps_pos Q n) s hgm hL hp0
    have he : (fun y => ‖F n y‖^p) = (dom Q (eps Q n) k).indicator (fun y => ‖T n y‖^p) := by
      funext y
      by_cases hy : y ∈ dom Q (eps Q n) k <;>
        simp [F,hy,Real.zero_rpow hp0.ne']
    rw [he]
    unfold F
    rw [integrable_indicator_iff (dom_meas _ _ _),integrable_indicator_iff (dom_meas _ _ _),
      integral_indicator (dom_meas _ _ _), IntegrableOn,IntegrableOn,restrict_cores _ (eps_pos Q n).le]
    exact ⟨hi,hn,hb.trans (mul_le_mul_of_nonneg_left
      (hg.kernel_Lp hd (eps_pos Q n) (eps_le Q n) s hp0 hh hq1) (Real.rpow_nonneg hl _))⟩
  have hv : ∀ᵐ y ∂cores Q 0 k, Tendsto (fun n => F n y) atTop (𝓝 (g y * (gas d s y : ℂ))) := by
    filter_upwards [eventual_good Q k] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [hy] with n hn
    unfold F T
    rw [Set.indicator_of_mem hn.1,kernel_eq hg hd (eps_pos Q n) s hs
      (fun i => hn.1 i (Set.mem_univ _)) hn.2]
  obtain ⟨hi,ht⟩ := vitali hp hm (fun n => (hF n).1) (fun n => (hF n).2.1)
    (fun n => (hF n).2.2) hv
  refine ⟨hi,ht.congr fun n => ?_⟩
  unfold F
  rw [integral_indicator (dom_meas _ _ _),restrict_cores _ (eps_pos Q n).le]

end Debye.Plasma
