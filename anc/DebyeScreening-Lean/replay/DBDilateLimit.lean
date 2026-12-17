import DBDilateLaw

/-! Transfer of joint convergence and integrated vertex moments to the
dilated net. The exhaustion can be translated and need not be nested. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye

variable {ν : Square → Law} {μ : Law} {b : Wall}

theorem Joint.dilate (h : Joint b ν μ) (r : ℝ) (hr : 0 < r) (d : ℝ) :
    Joint b (fun q => (ν (Dilation.box r hr q)).map (Dilation.map r hr d))
      (μ.map (Dilation.map r hr d)) := by
  intro n m f w hp G hG bG
  have hh := h n m (Dilation.test r hr ∘ f) (Dilation.weight r hr d ∘ w)
    (hp.imp_right fun hf i => Dilation.neutral r hr _ (hf i)) G hG bG
  have hi (ρ : Law) :
      (∫ a, G (finiteView f w a) ∂ρ.map (Dilation.map r hr d)) =
      ∫ a, G (finiteView (Dilation.test r hr ∘ f) (Dilation.weight r hr d ∘ w) a) ∂ρ := by
    exact integral_map (μ := ρ) (Dilation.measurable_map r hr d).aemeasurable
      (hG.measurable.comp (measurable_view f w)).aestronglyMeasurable
  simp_rw [hi]
  exact hh.comp (Dilation.exhaustion r hr)

theorem VertexMoments.dilate (h : VertexMoments ν μ) (r : ℝ) (hr : 0 < r) (d : ℝ) :
    VertexMoments (fun q => (ν (Dilation.box r hr q)).map (Dilation.map r hr d))
      (μ.map (Dilation.map r hr d)) := by
  intro k s w
  obtain ⟨hp,hq,ht⟩ := h k s (Dilation.weight r hr d ∘ w)
  have hi (ρ : Law) : Integrable (vertexProd s w) (ρ.map (Dilation.map r hr d)) ↔
      Integrable (vertexProd s (Dilation.weight r hr d ∘ w)) ρ :=
    integrable_map_measure (measurable_vertexProd s w).aestronglyMeasurable
      (Dilation.measurable_map r hr d).aemeasurable
  refine ⟨(hi _).2 hp,fun _ => (hi _).2 (hq _),?_⟩
  have he (ρ : Law) : (∫ a, vertexProd s w a ∂ρ.map (Dilation.map r hr d)) =
      ∫ a, vertexProd s (Dilation.weight r hr d ∘ w) a ∂ρ := by
    rw [integral_map (Dilation.measurable_map r hr d).aemeasurable
      (measurable_vertexProd s w).aestronglyMeasurable]
    rfl
  simp_rw [he]
  exact ht.comp (Dilation.exhaustion r hr)

end Debye

#print axioms Debye.Joint.dilate
#print axioms Debye.VertexMoments.dilate
