import DBTiltBridge
import DBLevy
import DBMeshTransfer

/-! # Joint Dirichlet mesh limit under activation

The hypotheses at zero activity concern finite volume only. There is no
uniformity in volume here: for every fixed vessel first take the mesh
to zero. This permits the later use of the thermodynamic filter. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Debye

theorem Grid.MixedLimit.fourierInput {I : Type} {l : Filter I} {μ : Law} {ν : I → Law}
    (h : Grid.MixedLimit l ν μ) (b : Wall) : Debye.MixedLimit l ν μ b :=
  fun _ _ c f s w _ => h c f s w

theorem dirichlet_real_of_jointAlong {I : Type} {l : Filter I} {μ : Law} {ν : I → Law}
    (h : JointAlong l ν μ .D) : RealLimit l ν μ := by
  intro I hI p g hg hb
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFin I
  have hc : Continuous (fun a : (Fin (Fintype.card I) → ℝ) × (Fin 0 → ℂ) =>
      g (fun j => a.1 (e j))) :=
    hg.comp (continuous_pi fun i => (continuous_apply _).comp continuous_fst)
  obtain ⟨C,hC⟩ := hb
  have H := h _ 0 (p ∘ e.symm) Fin.elim0 (Or.inl rfl) _ hc ⟨C,fun a => hC _⟩
  simpa only [Function.comp_apply,finiteView,Equiv.symm_apply_apply] using H

variable {d bK : ℝ}

theorem activate_D_all (hd : 0 < d)
    (h : ∀ q, ∃ μ Z, FiniteLaw d 0 .D q μ Z ∧ HasVertexExp μ ∧
      Grid.MixedLimit atTop (Grid.dirichlet d 0 bK q) μ ∧
      UniformVertexExp (Grid.dirichlet d 0 bK q) atTop) (z : ℝ) :
    ∃ ν, ∃ Z : Square → ℝ, MeshD d z bK ν ∧
      ∀ q, FiniteLaw d z .D q (ν q) (Z q) ∧ HasVertexExp (ν q) ∧
      Grid.MixedLimit atTop (Grid.dirichlet d z bK q) (ν q) ∧
      UniformVertexExp (Grid.dirichlet d z bK q) atTop ∧
      JointAlong atTop (Grid.dirichlet d z bK q) (ν q) .D ∧
      Tendsto (fun N => ∫ a, Real.exp (perturbVertex z (collar q).window a)
        ∂Grid.dirichlet d 0 bK q N) atTop (𝓝 (Z q)) := by
  choose ρ P h₀ he hl hu using h
  choose ν Z hf hm hc hb hn using
    fun q => Grid.activate_dirichlet hd (h₀ q) (he q) (hl q) (hu q) z
  have hj (q : Square) : JointAlong atTop (Grid.dirichlet d z bK q) (ν q) .D := by
    have := (hf q).normalized.2
    have : ∀ N, IsProbabilityMeasure (Grid.dirichlet d z bK q N) := Grid.dirichlet_prob hd z bK q
    exact (Grid.MixedLimit.fourierInput (@hc q) .D).joint (Grid.dirichlet_has_exp hd z bK q) (hm q) (hb q)
  exact ⟨ν,Z,fun q => dirichlet_real_of_jointAlong (hj q),
    fun q => ⟨hf q,hm q,hc q,hb q,hj q,hn q⟩⟩

end Debye
