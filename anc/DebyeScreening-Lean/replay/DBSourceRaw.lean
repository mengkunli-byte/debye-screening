import DBSourceIntegral

/-! Remove the circle cutoff in the shift formula. The only approximation
is replacing the circle mean in the smooth exponential by its centre value.
The entire cost is proportional to the first absolute moment of the signed
correlation kernel, independent of the radius. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye
open Contour Grid

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
  {V : Ω → Weight → ℂ} {Q : Square} {d ε : ℝ} {b : Wall} {f : Test} {k : ℕ}

theorem GaussianBox.lift_error (hg : GaussianBox b Q d μ X)
    (hd : 0 < d) (hd1 : d < 1) (hf : tsupport f.1 ⊆ Q.inside)
    (s : Fin k → Bool) (w : Fin k → Weight) :
    ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ‖(∫ x, phase (RealField (f.source d) x) * vertexProd s w x ∂cutLaw Q d ε μ X) -
        sourceMass d f * ∫ x, vertexProd s (fun i => liftWeight f (s i) (w i)) x
          ∂cutLaw Q d ε μ X‖ ≤ δ * B := by
  obtain ⟨q,hq,hq1⟩ := exists_between hd1
  obtain ⟨C,hC⟩ := markedWeight.bdd s w
  have h₀ := (norm_nonneg _).trans (hC 0)
  refine ⟨‖sourceMass d f‖*C*Onsager.coeff (uvCost d q 1 Q) (d/q*1) k, fun δ hδ => ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Q.pos),
    uniform_signal Q f s hδ] with ε he hr hs
  obtain ⟨hu,hv⟩ := hg.lift_kernel hd hf he s w
  let w' := fun i => liftWeight f (s i) (w i)
  have hi : Integrable (circleKernel μ X d ε s) (cores Q ε k) := by
    have := cores_finite Q ε k
    exact (integrable_const _).mono' (hg.kernel_meas he s).aestronglyMeasurable
      (ae_of_all _ (hg.kernel_dom he s))
  obtain ⟨L,hL⟩ := markedWeight.bdd s w'
  have hi' : Integrable (fun y => markedWeight s w' y * circleKernel μ X d ε s y)
      (cores Q ε k) :=
    hi.bdd_mul (markedWeight.measurable s w').aestronglyMeasurable (ae_of_all _ hL)
  rw [hv,hg.circle_prod he,← integral_const_mul,← integral_sub hu (hi'.const_mul _)]
  refine le_trans (norm_integral_le_of_norm_le
    (hi.norm.const_mul (δ*(‖sourceMass d f‖*C))) ?_) ?_
  · filter_upwards [ae_cores Q ε k] with y hy
    unfold w'
    rw [shiftKernel,markedWeight.lift]
    let r := signal s (fun i => (probes y ε i).read Q f.1)
    let t := signal s (fun i => f.1 (y i))
    let A := sourceMass d f
    let K := circleKernel μ X d ε s y
    let W := markedWeight s w y
    change ‖A * (W * (r:ℂ) * K) - A * (W * (t:ℂ) * K)‖ ≤ δ*(‖A‖*C) * ‖K‖
    rw [show A * (W * (r:ℂ) * K) - A * (W * (t:ℂ) * K) =
      ((↑(r-t) : ℂ)*(A*W))*K by push_cast; ring, norm_mul, norm_mul, norm_mul,
        Complex.norm_real,Real.norm_eq_abs]
    gcongr
    exacts [hs _ hy,hC _]
  · rw [integral_const_mul,← mul_assoc δ (‖sourceMass d f‖*C)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Real.rpow_one] using
      hg.kernel_Lp hd he (le_of_lt hr) s zero_lt_one (by simpa using hq.le) hq1

theorem GaussianBox.lift_raw (hg : GaussianBox b Q d μ X)
    (hv : VertexLimit Q d μ X V) (hd : 0 < d) (hd1 : d < 1)
    (hf : tsupport f.1 ⊆ Q.inside) (s : Fin k → Bool) (w : Fin k → Weight) :
    (∫ x, phase (RealField (f.source d) x) * vertexProd s w x ∂μ.map (rawSample X V)) =
      sourceMass d f * ∫ x, vertexProd s (fun i => liftWeight f (s i) (w i)) x
        ∂μ.map (rawSample X V) := by
  have h := hg.mixed_cut hv (hg.cut_uniform hd hd1)
  have h₁ := h 1 k (fun _ => 1) (fun _ => f.source d) s w (.inl rfl)
  have h₂ := h 0 k Fin.elim0 Fin.elim0 s (fun i => liftWeight f (s i) (w i)) (.inl rfl)
  simp only [Grid.charMixed,Grid.probeMix,Fintype.sum_unique,one_mul,
    Finset.univ_eq_empty,Finset.sum_empty,Grid.phase_zero] at h₁ h₂
  obtain ⟨B,hB⟩ := hg.lift_error hd hd1 hf s w
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have hlim : Tendsto (fun δ:ℝ => δ * B) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,zero_mul] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Ioi (0:ℝ)) (tendsto_id (x:=𝓝 (0:ℝ)))).mul_const B
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact le_of_tendsto (h₁.sub (h₂.const_mul (sourceMass d f))).norm
    (smallRadius_tendsto.eventually (hB _ hδ))

end Debye
#print axioms Debye.GaussianBox.lift_raw
