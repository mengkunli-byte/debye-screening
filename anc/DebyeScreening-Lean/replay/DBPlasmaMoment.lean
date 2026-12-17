import DBPlasmaWeighted

/-! Bare Gaussian mixed moments at zero real frequency. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Plasma
open Grid Radial Contour

variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {Q : Square} {d : ℝ} {X : Ω → Probe → ℝ} {V : Ω → Weight → ℂ}

theorem mark_limit (hg : GaussianBox .P Q d μ X) (hv : VertexLimit Q d μ X V)
    (hd : 0 < d) (hd1 : d < 1) (s : Fin k → Bool) (w : Fin k → Weight) :
    Tendsto (fun n => ∫ y, markedWeight s w y * circleKernel μ X d (eps Q n) s y ∂cores Q (eps Q n) k)
      atTop (𝓝 (∫ a, vertexProd s w a ∂μ.map (rawSample X V))) := by
  have hi : ∀ n, IsProbabilityMeasure (cutLaw Q d (eps Q n) μ X) :=
    fun n => hg.cut_prob (eps_pos Q n)
  have := hg.raw_prob hv
  have h : JointAlong atTop (fun n => cutLaw Q d (eps Q n) μ X) (μ.map (rawSample X V)) .D :=
    fun i j f w hf G hc hb => (hg.joint_cut hv i j f w hf G hc hb).comp (eps_small Q)
  have hu : UniformVertexExp (fun n => cutLaw Q d (eps Q n) μ X) atTop := by
    intro w t ht
    obtain ⟨C,hC⟩ := hg.cut_uniform hd hd1 w t ht
    exact ⟨C,(eps_small Q).eventually hC⟩
  have hh := h.mixed hu 0 k Fin.elim0 Fin.elim0 s w (Or.inl rfl)
  simp only [charMixed,probeMix,Finset.univ_eq_empty,Finset.sum_empty,phase,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] at hh
  exact hh.congr fun n => hg.circle_prod (eps_pos Q n) s w

theorem moments_neutral (hg : GaussianBox .P Q d μ X) (hv : VertexLimit Q d μ X V)
    (hd : 0 < d) (hd1 : d < 1) (s : Fin k → Bool) (w : Fin k → Weight)
    (hs : ∑ i, charge (s i) = 0) :
    (∫ a, vertexProd s w a ∂μ.map (rawSample X V)) =
      ∫ y, markedWeight s w y * (gas d s y : ℂ) ∂cores Q 0 k := by
  obtain ⟨L,hL⟩ := markedWeight.bdd s w
  exact tendsto_nhds_unique (mark_limit hg hv hd hd1 s w)
    (weighted hg hd hd1 s hs (markedWeight.measurable s w) hL).2

theorem moments_off (hg : GaussianBox .P Q d μ X) (hv : VertexLimit Q d μ X V)
    (hd : 0 < d) (hd1 : d < 1) (s : Fin k → Bool) (w : Fin k → Weight)
    (hs : ∑ i, charge (s i) ≠ 0) :
    (∫ a, vertexProd s w a ∂μ.map (rawSample X V)) = 0 := by
  refine tendsto_nhds_unique (mark_limit hg hv hd hd1 s w) (tendsto_const_nhds.congr ?_)
  intro n
  rw [← integral_zero (μ:=cores Q (eps Q n) k) (G:=ℂ)]
  apply integral_congr_ae
  filter_upwards [ae_cores Q (eps Q n) k] with y hy
  rw [kernel_off hg (eps_pos Q n) s hs hy,mul_zero]

theorem gas_int (hg : GaussianBox .P Q d μ X)
    (hd : 0 < d) (hd1 : d < 1) (s : Fin k → Bool)
    (hs : ∑ i, charge (s i) = 0) : Integrable (gas d s) (cores Q 0 k) := by
  have h := (weighted hg hd hd1 s hs (g:=fun _ => (1:ℂ)) measurable_const
    (L:=1) (fun _ => by simp)).1
  simp only [one_mul] at h
  simpa only [RCLike.re_to_complex,Complex.ofReal_re] using h.re

end Debye.Plasma
