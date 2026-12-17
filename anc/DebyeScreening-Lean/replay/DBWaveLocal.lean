import DBWaveBudget
open Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace Debye.Grid
open Shell
variable {n m r : ℕ}



/-- Uses only height differences on the stated patch. -/
def InPatch {K : Type*} (p:Site n) (r:ℕ) (f: Heights n → K) : Prop :=
  ∀ x y c, (∀ j,shellIdx p j ≤ r → x j-y j=c) → f x=f y

lemma InPatch.condense {K : Type*} {p:Site n} {f : Heights n → K}
    (hf:InPatch p r f) (x:Heights n) : f (shadeMap p r x)=f x := by
  obtain ⟨a,ha⟩ := shade_agree p r x
  exact (hf x _ a ha).symm

lemma InPatch.erode {K : Type*} {p q:Site n} {s:ℕ} {f : Heights n → K}
    (hf:InPatch p r f) (h:shellIdx q p+r ≤ s) : InPatch q s f :=
  fun x y c he => hf x y c fun j hj => he j
    ((shell_tri q p j).trans ((Nat.add_le_add_left hj _).trans h))

variable {ι:Type} [Fintype ι] {p : ι → Site n} {A d σ:ℝ}
variable {f : ι → Heights n → ℝ}

lemma InPatch.int {p:Site n} {f:Heights n → ℝ} (h:InPatch p r f)
    {μ : Measure (Heights n)} (hf:Measurable f) :
    (∫ x,f x ∂μ.map (shadeMap p r)) = ∫ x,f x ∂μ := by
  rw [integral_map (shadeMap p r).continuous.aemeasurable hf.aestronglyMeasurable]
  simp_rw [h.condense]

lemma InPatch.lp {p:Site n} {f:Heights n → ℝ} (h:InPatch p r f)
    {μ : Measure (Heights n)} (hf:Measurable f) (hi:MemLp f 2 μ) :
    MemLp f 2 (μ.map (shadeMap p r)) := by
  rw [memLp_map_measure_iff hf.aestronglyMeasurable (shadeMap p r).continuous.aemeasurable]
  simp only [Function.comp_def,h.condense]
  exact hi

/-- Explicit Gaussian comparison exponent for zero-charge local factors. -/
theorem Multiplicity.variance (hp:Multiplicity p r A) (ha:0<A) (hr:0<r)
    (b:Site n) (hd:0<d) (hσ:0≤σ)
    (hl:∀ i,InPatch (p i) r (f i)) (hf:∀ i,Measurable (f i))
    (hi:∀ i,MemLp (f i) 2 (waveGaussian b hd σ)) :
    (∫ x,(∑ i,(f i x - ∫ y,f i y ∂waveGaussian b hd σ))^2 ∂waveGaussian b hd σ) ≤
    6432*A*∑ i,∫ y,(f i y)^2 ∂waveGaussian b hd σ := by
  have := wave_gaussian b hd hσ
  have hc : 0 < (402*A)⁻¹ := by positivity
  have hu := hp.wave_budget hc (mul_inv_cancel₀ (by positivity)).le hr b hd hσ
  have hh := GBL.BL_l2 (wave_zero b hd hσ) hu hc (fun i => shadeMap (p i) r)
    (fun i => shade_zero _ _) f hf (fun i => (hl i).lp (hf i) (hi i))
  have hl' (i:ι) : InPatch (p i) r (fun y => (f i y)^2) := fun x y z h => by
    dsimp; rw [hl i x y z h]
  have hj (i:ι) := (hl' i).int (μ:=waveGaussian b hd σ) (by fun_prop)
  simp_rw [(hl _).condense,(hl _).int (hf _),hj] at hh
  rw [inv_mul_le_iff₀ (by positivity)] at hh
  exact hh.trans (le_of_eq (by ring))

theorem Multiplicity.exponential (hp:Multiplicity p r A) (ha:0<A) (hr:0<r)
    (b:Site n) (hd:0<d) (hσ:0≤σ)
    (hl:∀ i,InPatch (p i) r (f i)) (hf:∀ i,Measurable (f i))
    (M:ι → ℝ)
    (hi:∀ i,(∫⁻ x,ENNReal.ofReal (Real.exp (402*A*f i x)) ∂waveGaussian b hd σ) ≤
      ENNReal.ofReal (Real.exp (M i))) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (∑ i,f i x)) ∂waveGaussian b hd σ) ≤
      ENNReal.ofReal (Real.exp ((402*A)⁻¹*∑ i,M i)) := by
  have := wave_gaussian b hd hσ
  have hc : 0 < (402*A)⁻¹ := by positivity
  have hu := hp.wave_budget hc (mul_inv_cancel₀ (by positivity)).le hr b hd hσ
  let g (i:ι) (x:Heights n) := Real.exp (402*A*f i x)
  have hg (i:ι) : InPatch (p i) r (g i) := fun x y z h => by unfold g; rw [hl i x y z h]
  have hm (i:ι) : Measurable (g i) := by unfold g; fun_prop
  have hj (i:ι) : Integrable (g i) (waveGaussian b hd σ) := by
    refine ⟨(hm i).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (.of_forall (fun x => (Real.exp_pos _).le))).mpr ?_⟩
    exact (hi i).trans_lt ENNReal.ofReal_lt_top
  have hj' (i:ι) : Integrable (g i) ((waveGaussian b hd σ).map (shadeMap (p i) r)) := by
    rw [integrable_map_measure (hm i).aestronglyMeasurable
      (shadeMap (p i) r).continuous.aemeasurable]
    simp only [Function.comp_def,(hg i).condense]
    exact hj i
  have hh := GBL.BL (wave_zero b hd hσ) hu hc (fun i => shadeMap (p i) r)
    (fun i => shade_zero _ _) g hj' (fun _ _ => (Real.exp_pos _).le)
  have ht (x:Heights n) : (∏ i,g i x)^(402*A)⁻¹ = Real.exp (∑ i,f i x) := by
    unfold g
    rw [←Real.exp_sum,←mul_sum,←Real.exp_mul,mul_assoc,mul_comm (∑ i,f i x),mul_inv_cancel_left₀ (by positivity : 402*A≠0)]
  simp_rw [(hg _).condense,(hg _).int (hm _),ht] at hh
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_comm (402*A)⁻¹,Real.exp_mul, Real.exp_sum]
  have hv (i:ι) := integral_nonneg (μ:=waveGaussian b hd σ)
    (f:=g i) (fun _ => (Real.exp_pos _).le)
  refine Real.rpow_le_rpow (prod_nonneg fun i _ => hv i)
    (prod_le_prod₀ (fun i _ => hv i) fun i _ => ?_) hc.le
  refine (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hj i) (.of_forall fun x => (Real.exp_pos _).le)]
  exact hi i

end Debye.Grid

