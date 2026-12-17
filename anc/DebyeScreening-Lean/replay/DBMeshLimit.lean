import DBCharMatch
import DBPixelLimit

/-! The bare, fixed-volume ultraviolet limit. Arbitrary bounded,
compactly supported measurable weights are integrated over pixels;
their values at the centers are never used. -/
open MeasureTheory Filter Topology Real Finset
noncomputable section
namespace Debye
open Grid Contour
variable {d : ℝ} {q : Square} {b : Wall}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
  {V : Ω → Weight → ℂ}

theorem GaussianBox.mesh_mixed (hg : GaussianBox b q d μ X)
    (hv : VertexLimit q d μ X V) (hd : 0 < d) (hd1 : d < 1) (hb : b ≠ .P) :
    Grid.MixedLimit atTop (fun N =>
      (bareGrid b d q N).map (sample q.center (mesh N) d (renorm d)))
      (μ.map (rawSample X V)) := by
  obtain ⟨t,ht,ht1⟩ := exists_between hd1
  obtain ⟨B,hB,hb'⟩ := bareGrid_major b q (renorm d) hd (hd.trans ht)
  have hp : 1 < t/d := (one_lt_div hd).2 ht
  have hq : d*(t/d) ≤ t := (mul_div_cancel₀ t hd.ne').le
  have : ∀ N, IsProbabilityMeasure (bareGrid b d q N) := bareGrid_prob b q hd
  intro l k c f s w
  let F := fun N => mixedAtom (bareGrid b d q N) q.center (mesh N) d (renorm d) c f s
  have hT : Tendsto (fun a => ∫ x, markedWeight s w x * mixedRing μ X d a c f s x
      ∂cores q a k) (𝓝[>] (0:ℝ)) (𝓝 (charMixed (μ.map (rawSample X V)) c f s w)) := by
    refine (hg.mixed_cut_all hv (hg.cut_uniform hd hd1) c f s w).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact hg.ring_eq ha c f s w
  have hl := Grid.pixel_limit hp s w F (fun a => mixedRing μ X d a c f s)
    (atom_power hd hp hq ht1 hB hb' c f s) (hg.ring_power hd hp hq ht1 c f s)
    (hg.char_match hd hb c f s) hT
  exact hl.congr fun N => (atom_eq _ _ _ _ _ _ _ _ _).symm

theorem FiniteLaw.mesh_mixed {ν : Law} {Z : ℝ} (h : FiniteLaw d 0 b q ν Z)
    (hd : 0 < d) (hd1 : d < 1) (hb : b ≠ .P) :
    Grid.MixedLimit atTop (fun N =>
      (bareGrid b d q N).map (sample q.center (mesh N) d (renorm d))) ν := by
  obtain ⟨Ω,m,μ,X,V,hg,hv,_,_,rfl⟩ := h
  have := hg.1
  have h0 : logTilt q 0 V = 0 := by ext; simp [logTilt]
  rw [h0,tilted_zero]
  intro l k c f s w
  exact hg.mesh_mixed hv hd hd1 hb c f s w

theorem FiniteLaw.mesh_bare_D {ν : Law} {Z : ℝ} (h : FiniteLaw d 0 .D q ν Z)
    (hd : 0 < d) (hd1 : d < 1) :
    Grid.MixedLimit atTop (dirichlet d 0 (renorm d) q) ν := by
  intro l k c f s w
  simpa only [dirichlet,act,zero_mul,bareGrid,ite_true] using h.mesh_mixed hd hd1 (by decide) c f s w

theorem FiniteLaw.mesh_bare_N {ν : Law} {Z : ℝ} (h : FiniteLaw d 0 .N q ν Z)
    (hd : 0 < d) (hd1 : d < 1) :
    Grid.MixedLimit atTop (neumann d 0 (renorm d) q) ν := by
  intro l k c f s w
  simpa [neumann,act,bareGrid,freeLaw_zero _ hd] using h.mesh_mixed hd hd1 (by decide) c f s w

end Debye
