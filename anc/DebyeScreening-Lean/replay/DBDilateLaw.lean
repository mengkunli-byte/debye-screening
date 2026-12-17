import DBDilateGaussian
import DBCircleLimit
import DBTiltBridge

/-! Exact dilation of the continuum square, at the level of the observed
law and the bare-relative partition function. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye
namespace Dilation
variable (r : ℝ) (hr : 0 < r)

lemma core_meas (q : Square) (a : ℝ) : MeasurableSet (q.core a) :=
  (isOpen_lt (by fun_prop) continuous_const : IsOpen (q.core a)).measurableSet

lemma regular (q : Square) (d : ℝ) {ε : ℝ} (hε : 0 < ε) (w : Weight) (y : Probe → ℝ) :
    regularized q d ε w (y ∘ probe r hr) =
      regularized (box r hr q) d (r*ε) (weight r hr d w) y := by
  have hm := region_scale r hr (core_meas q ε) (core_meas (box r hr q) (r*ε))
    (fun x => core r hr q x ε) (fun x => w x * phase (y (.circle (r • x) (r*ε))))
  simp only [smul_inv_smul₀ hr.ne'] at hm
  simp only [regularized,weight,Function.comp_apply,probe,smul_mul_assoc]
  rw [integral_smul,hm,smul_smul,smul_smul,Real.mul_rpow hr.le hε.le,
    Real.rpow_sub hr,Real.rpow_two,Real.rpow_neg hr.le]
  congr 1
  have := Real.rpow_pos_of_pos hr d
  field_simp

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {X : Ω → Probe → ℝ}
    {V : Ω → Weight → ℂ} {q : Square} {b : Wall} {d : ℝ}

lemma vertex (hv : VertexLimit (box r hr q) d ρ X V) :
    VertexLimit q d ρ (fun a => X a ∘ probe r hr) (fun a => V a ∘ weight r hr d) := by
  refine ⟨Measurable.of_eval (fun i => (measurable_pi_apply _).comp hv.1),fun w => ?_⟩
  obtain ⟨hp,hk,ht⟩ := hv.2 (weight r hr d w)
  refine ⟨hp,fun ε hε => ?_,?_⟩
  · simp_rw [regular r hr q d hε]
    exact hk _ (mul_pos hr hε)
  · have hT : Tendsto (fun ε : ℝ => r*ε) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa only [id_eq,mul_zero] using
        (((continuousWithinAt_id : ContinuousWithinAt id (Ioi (0:ℝ)) 0).tendsto : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul r),by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mul_pos hr hε⟩
    refine (ht.comp hT).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply,regular r hr q d (show 0 < ε from hε)]

lemma log_eq (hg : GaussianBox b (box r hr q) d ρ X)
    (hv : VertexLimit (box r hr q) d ρ X V) {z : ℝ} (hz : z*r^(d-2:ℝ)=1) :
    logTilt q z (fun a => V a ∘ weight r hr d) =ᵐ[ρ] logTilt (box r hr q) 1 V := by
  have := hg.1
  let T : Fin 2 → Weight := ![weight r hr d q.window,(box r hr q).window]
  have hT : TendstoInMeasure ρ
      (fun j a i => regularized (box r hr q) d (smallRadius j) (T i) (X a))
      atTop (fun a i => V a (T i)) :=
    tendstoInMeasure_vector fun i => (hv.in_measure (T i)).comp smallRadius_tendsto
  obtain ⟨s,_,hS⟩ := hT.exists_seq_tendsto_ae
  filter_upwards [hS] with a ha
  have hp := tendsto_pi_nhds.mp ha
  have he : V a (weight r hr d q.window) = r^(d-2) • V a (box r hr q).window := by
    apply tendsto_nhds_unique (hp 0)
    refine ((hp 1).const_smul (r^(d-2))).congr' (Eventually.of_forall (fun i => ?_))
    change r^(d-2) • regularized (box r hr q) d (smallRadius (s i))
        (box r hr q).window (X a) =
      regularized (box r hr q) d (smallRadius (s i)) (weight r hr d q.window) (X a)
    rw [← window]
    simp only [regularized,weight,unscaled,smul_mul_assoc,integral_smul]
    exact smul_comm _ _ _
  simp only [logTilt,Function.comp_apply,he,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,← mul_assoc,hz]

end Dilation

theorem FiniteLaw.dilate {r d z Z : ℝ} {b : Wall} {q : Square} {ν : Law}
    (hr : 0 < r) (h : FiniteLaw d 1 b (Dilation.box r hr q) ν Z)
    (hz : z * r^(d-2:ℝ) = 1) : FiniteLaw d z b q (ν.map (Dilation.map r hr d)) Z := by
  obtain ⟨Ω,H,ρ,X,V,hg,hv,hi,rfl,rfl⟩ := h
  have he := Dilation.log_eq r hr hg hv hz
  have hE := he.fun_comp Real.exp
  refine ⟨Ω,H,ρ,_,_,Dilation.gaussian r hr hg,Dilation.vertex r hr hv,
    hi.congr hE.symm,integral_congr_ae hE.symm,?_⟩
  rw [Measure.map_map (Dilation.measurable_map r hr d) (raw_meas hg hv),tilted_congr he]
  rfl

theorem finiteFamily.dilate {r d z : ℝ} {ν : Family} {Z : Partitions} (hr : 0 < r)
    (h : finiteFamily d 1 ν Z) (hz : z * r^(d-2:ℝ) = 1) :
    finiteFamily d z (fun b q => (ν b (Dilation.box r hr q)).map (Dilation.map r hr d))
      (fun b q => Z b (Dilation.box r hr q)) :=
  fun b q => (h b (Dilation.box r hr q)).dilate hr hz

end Debye

#print axioms Debye.finiteFamily.dilate
