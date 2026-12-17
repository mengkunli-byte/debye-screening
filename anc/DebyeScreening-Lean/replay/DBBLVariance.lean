import DBBLBound
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ProbabilityTheory
namespace Debye.GBL
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsGaussian μ]

variable {ι : Type} [Fintype ι] {a : ι → E → ℝ}
    {b : ι → E → StrongDual ℝ E} {c : ℝ} {V : ι → Set E}



variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]

section Single
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} {B : ℝ}


def cap (n:ℕ) (f : Ω → ℝ) := {x | |f x| ≤ n}.indicator f

lemma cap_meas (h:Measurable f) (n:ℕ) : Measurable (cap n f) :=
  h.indicator (measurableSet_le (continuous_abs.measurable.comp h) measurable_const)

omit [MeasurableSpace Ω] in
lemma cap_le (n:ℕ) (x:Ω) : |cap n f x| ≤ |f x| ∧ |cap n f x| ≤ n := by
  unfold cap
  by_cases h : |f x| ≤ n
  · simpa [Set.indicator_of_mem (show x ∈ {x | |f x| ≤ n} from h)]
  · simp [Set.indicator_of_notMem (show x ∉ {x | |f x| ≤ n} from h),abs_nonneg]

def residual (ν : Measure Ω) (n:ℕ) (f : Ω → ℝ) (x : Ω) := cap n f x - ∫ z,cap n f z ∂ν

lemma residual_mean (ν : Measure Ω) [IsProbabilityMeasure ν] (n:ℕ) (hf: Measurable f) :
    (∫ x,residual ν n f x ∂ν) = 0 := by
  have hi := boundM (ν:=ν) (cap_meas hf n) (fun x => (cap_le n x).2)
  unfold residual
  rw [integral_sub (hi.integrable (by norm_num)) (integrable_const _)]
  simp

lemma residual_bound (ν : Measure Ω) [IsProbabilityMeasure ν] (n:ℕ) (f : Ω → ℝ) (x:Ω) :
    |residual ν n f x| ≤ n + (n:ℝ) := by
  apply (abs_sub _ _).trans
  refine add_le_add (cap_le n x).2 ?_
  rw [←Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le_const (μ:=ν) (C:=↑n) (f:=cap n f)
    (.of_forall fun y => by simpa [Real.norm_eq_abs] using (cap_le (f:=f) n y).2))

lemma residual_var (n:ℕ) (hf: Measurable f) (hi: MemLp f 2 ν) :
    (∫ x,(residual ν n f x)^2 ∂ν) ≤ ∫ x,(f x)^2 ∂ν := by
  have h := boundM (ν:=ν) (cap_meas hf n) (fun x => (cap_le n x).2)
  unfold residual
  rw [←variance_eq_integral h.aemeasurable,variance_eq_sub h]
  exact (sub_le_self _ (sq_nonneg _)).trans (integral_mono h.integrable_sq hi.integrable_sq
    fun x => sq_le_sq.mpr (cap_le n x).1)

lemma residual_limit (hf: Measurable f) (hi: MemLp f 2 ν) (x:Ω) :
    Tendsto (fun n => residual ν n f x) atTop (𝓝 (f x - ∫ y,f y ∂ν)) := by
  have hl (x:Ω) : Tendsto (fun n => cap n f x) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (|f x|))] with n hn
    exact (Set.indicator_of_mem (s:={x | |f x| ≤ n}) hn f).symm
  have he : Tendsto (fun n => ∫ x,cap n f x ∂ν) atTop (𝓝 (∫ x,f x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖f y‖)
      (fun n => (cap_meas hf n).aestronglyMeasurable) (hi.integrable one_le_two).norm
      (fun n => .of_forall fun x => ?_) (.of_forall hl)
    simpa [Real.norm_eq_abs] using (cap_le (f:=f) n x).1
  exact (hl x).sub he
end Single

/-- Localization bound with explicit constant; no stationarity or nonsingularity. -/
theorem BL_l2 (hz : ZeroMean μ) (hb : Budget μ V c) (hc : 0 < c)
    (T : ι → E →L[ℝ] H) (ht : ∀ i,∀ x ∈ V i, T i x = 0) (f : ι → H → ℝ)
    (hf : ∀ i,Measurable (f i)) (hi : ∀ i, MemLp (f i) 2 (μ.map (T i))) :
    c * (∫ x,(∑ i, (f i (T i x) - ∫ y,f i y ∂μ.map (T i))) ^2 ∂μ) ≤
      16 * ∑ i,∫ y, f i y ^2 ∂μ.map (T i) := by
  let G (x:E) := ∑ i,(f i (T i x) - ∫ y,f i y ∂μ.map (T i))
  let r n i := residual (μ.map (T i)) n (f i)
  let F n (x:E) := ∑ i,r n i (T i x)
  let M := 16 * ∑ i,∫ y, f i y ^2 ∂μ.map (T i)
  have h0 : 0 ≤ M := mul_nonneg (by norm_num)
    (sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _)
  have hm (n:ℕ) (i:ι) : Measurable (r n i) := (cap_meas (hf i) n).sub measurable_const
  have hF (n:ℕ) : Measurable (F n) := by unfold F; fun_prop
  have hg : Measurable G := by unfold G; fun_prop
  have hx (x:E) : Tendsto (fun n => F n x) atTop (𝓝 (G x)) :=
    tendsto_finsetSum _ fun i _ => residual_limit (hf i) (hi i) _
  let W n x := ENNReal.ofReal (c * (F n x)^2)
  have hW (n:ℕ) : Measurable (W n) := by unfold W; fun_prop
  have h (n:ℕ) : (∫⁻ x,W n x ∂μ) ≤ ENNReal.ofReal M := by
    have hB (x:E) : |F n x| ≤ ∑ _i:ι, ((n:ℝ)+n) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => residual_bound _ n _ _)
    have hj := (boundM (ν:=μ) (hF n) hB).integrable_sq.const_mul c
    unfold W
    rw [←ofReal_integral_eq_lintegral_ofReal hj (.of_forall fun x => mul_nonneg hc.le
      (sq_nonneg _)),integral_const_mul]
    apply ENNReal.ofReal_le_ofReal
    exact (BL_bounded hz hb hc T ht (r n) (hm n)
      (fun i => residual_mean _ n (hf i)) (fun i y => residual_bound _ n _ _)).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => residual_var n (hf i) (hi i))
        (by norm_num))
  have hlt : (∫⁻ x, ENNReal.ofReal (c* (G x)^2) ∂μ) ≤ ENNReal.ofReal M := by
    refine le_trans ?_ ((lintegral_liminf_le (u:=atTop) hW).trans
      ((liminf_le_liminf (.of_forall h)).trans tendsto_const_nhds.liminf_eq.le))
    apply lintegral_mono
    intro x
    exact (ENNReal.tendsto_ofReal ((hx x).pow 2 |>.const_mul _)).liminf_eq.ge
  change c * (∫ x,G x^2 ∂μ) ≤ M
  rw [←integral_const_mul,integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun x => mul_nonneg hc.le (sq_nonneg _))
    (by apply Measurable.aestronglyMeasurable; fun_prop)]
  exact ENNReal.toReal_le_of_le_ofReal h0 hlt

end Debye.GBL

