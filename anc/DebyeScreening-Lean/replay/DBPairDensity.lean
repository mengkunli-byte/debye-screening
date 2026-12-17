import DBPairSimple
import DBCircleStep

/-! # Off-diagonal connected pair densities

One common Borel kernel for each pair of signs, with the original
constant and exponent. No extra integrability or covariance hypotheses. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye
namespace Pair

theorem approx_int {K : Set Space} {ρ : Space → ℂ} (hi : IntegrableOn ρ K)
    (s t : Bool) (w u : Weight) :
    Tendsto (fun n => ∫ z in K, test (approxW w n) (approxW u n) s t z * ρ z)
      atTop (𝓝 (∫ z in K, test w u s t z * ρ z)) := by
  have hm (g h : Weight) : Measurable (test g h s t) :=
    (signed_meas (g.meas.comp measurable_fst) s).mul (signed_meas (h.meas.comp measurable_snd) t)
  obtain ⟨A,hA⟩ := w.bdd
  obtain ⟨B,hB⟩ := u.bdd
  apply tendsto_integral_of_dominated_convergence
    (fun z => ((A+A)*(B+B))*‖ρ z‖)
    (fun n => (hm _ _).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (hi.norm.const_mul _)
  · intro n
    refine Eventually.of_forall fun z => ?_
    rw [Pi.mul_apply,norm_mul,test,norm_mul,signed_norm,signed_norm]
    have hw : ‖approxW w n z.1‖ ≤ A+A :=
      (app_bound w n z.1).trans (add_le_add (hA _) (hA _))
    have hu : ‖approxW u n z.2‖ ≤ B+B :=
      (app_bound u n z.2).trans (add_le_add (hB _) (hB _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul hw hu (norm_nonneg _) ((norm_nonneg _).trans hw))
      (norm_nonneg _)
  · refine Eventually.of_forall fun z => ?_
    have hs (b : Bool) (v : Weight) (x : Plane) :
        Tendsto (fun n => signed (approxW v n x) b) atTop (𝓝 (signed (v x) b)) := by
      cases b
      · exact (tendsto_star _).comp (approx_lim v x)
      · exact approx_lim v x
    exact ((hs s w z.1).mul (hs t u z.2)).mul_const _

theorem density_linear {μ : Law} {c : ℝ} (h : SingleBound μ c) (hl : Linear μ) :
    PairDensity μ c := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨C,hc,fun s t => ?_⟩
  have hf : Bound μ s t C c := h s t
  obtain ⟨ρ,hw⟩ := local_weak hc (kern_meas μ s t) (kern_major hc hf)
  refine ⟨ρ,fun q r D hd => ?_⟩
  have hi := (hw.2 _ ((compact q).prod (compact r))).1
  refine ⟨hi,hw.bound hc hf hd,fun w u ha hb => ?_⟩
  exact tendsto_nhds_unique ((approx_cov hf hl hd ha hb).congr'
    (Eventually.of_forall (approx_identity hw hc hf hl hd ha hb))) (approx_int hi s t w u)

end Pair

theorem SingleBound.density {d z bK c : ℝ} {ν : Square → Law} {μ : Law}
    (h : SingleBound μ c) (hn : MarkMesh d z bK ν)
    (hv : MarkLimit Square.exhaust ν μ) : PairDensity μ c :=
  Pair.density_linear h (Pair.linear hn hv)

end Debye

#print axioms Debye.SingleBound.density
