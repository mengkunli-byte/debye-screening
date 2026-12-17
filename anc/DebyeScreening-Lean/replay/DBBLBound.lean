import DBBL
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

lemma boundM (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    MemLp f 2 ν := by
  exact MemLp.of_bound hf.aestronglyMeasurable _ (.of_forall (fun x => by
    simpa only [Real.norm_eq_abs] using hb x))

lemma bound_exp (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) {s : ℝ} (hs : |s| *B ≤ 1) :
    Integrable (fun x => Real.exp (s*f x)) ν := by
  refine (integrable_const (Real.exp 1)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    (.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    ((mul_le_mul_of_nonneg_left (hb x) (abs_nonneg s)).trans hs))

lemma bound_taylor (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) {s : ℝ} (hs : |s| *B ≤ 1)
    (hm : (∫ x, f x ∂ν) = 0) :
    (∫ x, Real.exp (s*f x) ∂ν) ≤ Real.exp (s^2 * ∫ x, f x ^2 ∂ν) := by
  have hp := boundM (ν:=ν) hf hb
  have hi := (hp.integrable (by norm_num)).const_mul s
  have hs' := hp.integrable_sq.const_mul (s^2)
  have h := integral_mono (μ:=ν) (bound_exp hf hb hs)
    (((integrable_const 1).add hi).add hs') (fun x => by
      have hh : |s*f x| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left
        (hb x) (abs_nonneg s)).trans hs
      dsimp
      linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hh)).2])
  simp only [integral_add' ((integrable_const _).add hi) hs', integral_add' (integrable_const _) hi,
    integral_const_mul,integral_const,probReal_univ,one_smul,hm,mul_zero,add_zero] at h
  exact h.trans (by simpa only [add_comm] using Real.add_one_le_exp (s^2 * ∫ x,f x ^2 ∂ν))

lemma pair_exp (x:ℝ) : x^2/4+2 ≤ Real.exp x + Real.exp (-x) := by
  have h (y:ℝ) (hy : 0 ≤ y) : y^2/4+2 ≤ Real.exp y + Real.exp (-y) := by
    have hb := Real.add_one_le_exp (y/2)
    have hsq : y^2/4 ≤ (Real.exp (y/2)-1)^2 := by
      nlinarith [mul_nonneg hy (sub_nonneg.mpr hb)]
    rw [show Real.exp y = Real.exp (y/2)^2 by
      rw [sq,←Real.exp_add]; ring_nf]
    have h2 : 3 ≤ 2*Real.exp (y/2)+Real.exp (-y) := by
      linarith [Real.add_one_le_exp (-y)]
    nlinarith
  rcases le_total 0 x with hx|hx
  · exact h x hx
  · simpa only [neg_sq,neg_neg,add_comm (Real.exp (-x))] using h (-x) (by linarith)
end Single

theorem BL_small (hz : ZeroMean μ) (hb : Budget μ V c) (hc : 0 < c)
    (T : ι → E →L[ℝ] H) (ht : ∀ i,∀ x ∈ V i, T i x = 0) (f : ι → H → ℝ)
    (hf : ∀ i,Measurable (f i)) (hm : ∀ i, (∫ y,f i y ∂μ.map (T i)) = 0)
    {B s:ℝ} (hb' : ∀ i y, |f i y| ≤ B) (hs : |s| * B ≤ 1) :
    (∫ x,Real.exp (c*s * ∑ i, f i (T i x)) ∂μ) ≤
      Real.exp (c*s^2 * ∑ i,∫ y, f i y ^2 ∂μ.map (T i)) := by
  have h := BL_exp hz hb hc T ht (fun i y => s*f i y)
    (fun i => bound_exp (hf i) (hb' i) hs) (by intro; fun_prop)
  simp only [←mul_sum,←mul_assoc] at h
  refine h.trans ?_
  rw [mul_assoc c, mul_comm c, Real.exp_mul, mul_sum, Real.exp_sum]
  exact Real.rpow_le_rpow (prod_nonneg (fun i _ => integral_nonneg
    fun _ => (Real.exp_pos _).le)) (prod_le_prod₀ (fun i _ => integral_nonneg
    fun _ => (Real.exp_pos _).le) (fun i _ => bound_taylor (hf i) (hb' i) hs (hm i))) hc.le

lemma find_small (c B v : ℝ) :
    ∃ s : ℝ, 0<s ∧ |s| * B ≤ 1 ∧ |c*s^2*v| ≤ 1 := by
  have ht : Continuous (fun s : ℝ => max (|s| *B) |c*s^2*v|) := by fun_prop
  obtain ⟨s,hs,h⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
    ((ht.continuousAt (x:=0)).continuousWithinAt.eventually
      (gt_mem_nhds (by simp : max (|(0:ℝ)| * B) |c*0^2*v| < 1)))).exists
  exact ⟨s,hs,max_le_iff.mp h.le⟩

theorem BL_bounded (hz : ZeroMean μ) (hb : Budget μ V c) (hc : 0 < c)
    (T : ι → E →L[ℝ] H) (ht : ∀ i,∀ x ∈ V i, T i x = 0) (f : ι → H → ℝ)
    (hf : ∀ i,Measurable (f i)) (hm : ∀ i, (∫ y,f i y ∂μ.map (T i)) = 0)
    {B:ℝ} (hb' : ∀ i y, |f i y| ≤ B) :
    c * (∫ x, (∑ i, f i (T i x)) ^2 ∂μ) ≤
      16 * ∑ i,∫ y, f i y ^2 ∂μ.map (T i) := by
  let v := ∑ i,∫ y, f i y ^2 ∂μ.map (T i)
  have hv : 0 ≤ v := sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _
  obtain ⟨s,hs,hs1,hs2⟩ := find_small c B v
  have hsn : |-s| * B ≤ 1 := by rwa [abs_neg]
  let F (x:E) := ∑ i, f i (T i x)
  have hF : Measurable F := by unfold F; fun_prop
  have hB (x:E) : |F x| ≤ ∑ _i:ι, B :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hb' _ _)
  have hi := (boundM (ν:=μ) hF hB).integrable_sq
  have hi' (a:ℝ) : Integrable (fun x => Real.exp (a * F x)) μ := by
    refine (integrable_const (Real.exp (|a| * ∑ _i:ι, B))).mono'
      (by apply Measurable.aestronglyMeasurable; fun_prop) (.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg a)))
  have H := integral_mono (((hi.const_mul ((c*s)^2/4))).add (integrable_const 2))
    ((hi' (c*s)).add (hi' (c*(-s)))) (fun x => by
      dsimp
      convert pair_exp (c*s*F x) using 1 <;> ring_nf)
  rw [integral_add' (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul, integral_add' (hi' _) (hi' _)] at H
  have H' := H.trans (add_le_add (BL_small hz hb hc T ht f hf hm hb' hs1)
    (BL_small hz hb hc T ht f hf hm hb' hsn))
  rw [neg_sq] at H'
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_le hs2)).2
  rw [abs_of_nonneg (by positivity : 0 ≤ c *s^2*v)] at h2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < c*s^2)
  change c*s^2 * (c*∫ x,F x^2 ∂μ) ≤ c*s^2 * (16*v)
  change _ ≤ Real.exp (c*s^2*v) + Real.exp (c*s^2*v) at H'
  linarith

end Debye.GBL

