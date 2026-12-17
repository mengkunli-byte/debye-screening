import DBLogMoment
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Existence of the actual mean-square circle vertex limit for each wall.
All frequencies use one realization. No assumption of cutoff convergence
or an external analytic estimate occurs in the argument. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye
namespace Radial
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma square_integral (U : Lp ℂ 2 μ) :
    (∫ ω, ‖U ω‖^2 ∂μ) = ‖U‖^2 := by
  apply Complex.ofReal_injective
  refine Eq.trans (integral_ofReal (𝕜:=ℂ) (f:=fun ω => ‖U ω‖^2) (μ:=μ)).symm ?_
  rw [Complex.ofReal_pow]
  refine Eq.trans ?_ (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) U)
  rw [L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ (fun i => by
    simp only [RCLike.inner_apply,Complex.mul_conj,Complex.sq_norm]
    rfl)

lemma complete_inner {F : ℝ → Lp ℂ 2 μ} {z : ℂ}
    (h : Tendsto (fun r : ℝ × ℝ => inner ℂ (F r.2) (F r.1))
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 z)) :
    ∃ U : Lp ℂ 2 μ, Tendsto F (𝓝[>] 0) (𝓝 U) := by
  let l := 𝓝[>] (0:ℝ)
  have h₁ : Tendsto Prod.fst (l ×ˢ l) l := tendsto_fst
  have h₂ : Tendsto Prod.snd (l ×ˢ l) l := tendsto_snd
  have hn : Tendsto (fun r : ℝ × ℝ =>
      inner ℂ (F r.1 - F r.2) (F r.1 - F r.2)) (l ×ˢ l) (𝓝 0) := by
    have ht := ((h.comp (h₁.prodMk h₁)).sub h).sub
      ((h.comp (h₂.prodMk h₁)).sub (h.comp (h₂.prodMk h₂)))
    rw [sub_self] at ht
    simpa only [inner_sub_left,inner_sub_right,Function.comp_apply] using ht
  have ht : Tendsto (fun r : ℝ × ℝ => ‖F r.1 - F r.2‖^2) (l ×ˢ l) (𝓝 0) := by
    simp_rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
    simpa only [RCLike.re_to_complex,Complex.zero_re] using!
      Complex.continuous_re.continuousAt.tendsto.comp hn
  have hc : Cauchy (map F l) := by
    refine cauchy_map_iff.mpr ⟨inferInstance,Metric.uniformity_basis_dist.tendsto_right_iff.mpr ?_⟩
    intro ε hε
    have h' := ht.sqrt
    rw [Real.sqrt_zero] at h'
    filter_upwards [h'.eventually (gt_mem_nhds hε)] with r hr
    change dist (F r.1) (F r.2) < ε
    simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _)] using hr
  exact CompleteSpace.complete hc

lemma actual_limit (Y : ℝ → Ω → ℂ) (h : ∀ a, 0 < a → MemLp (Y a) 2 μ)
    {z : ℂ} (hz : Tendsto (fun r : ℝ × ℝ => ∫ ω, Y r.1 ω * star (Y r.2 ω) ∂μ)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 z)) :
    ∃ G : Ω → ℂ, Measurable G ∧ MemLp G 2 μ ∧
      Tendsto (fun a => ∫ ω, ‖Y a ω - G ω‖^2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  let F := fun a => if ha : 0 < a then (h a ha).toLp (Y a) else 0
  have he (a) (ha : 0 < a) : ⇑(F a) =ᵐ[μ] Y a := by
    dsimp [F]
    rw [dite_eq_left ha]
    exact (h a ha).coeFn_toLp
  have hi : Tendsto (fun r : ℝ × ℝ => inner ℂ (F r.2) (F r.1))
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 z) := by
    refine hz.congr' ?_
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
      tendsto_snd.eventually self_mem_nhdsWithin] with r hr hr'
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [he _ hr,he _ hr'] with ω hω hω'
    rw [RCLike.inner_apply,hω,hω']
    rfl
  obtain ⟨U,hU⟩ := complete_inner hi
  refine ⟨U,(Lp.stronglyMeasurable U).measurable,Lp.memLp U,?_⟩
  have ht := (tendsto_iff_dist_tendsto_zero.mp hU).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [dist_eq_norm,← square_integral]
  refine integral_congr_ae ?_
  filter_upwards [he a ha,Lp.coeFn_sub (F a) U] with ω hω hω'
  rw [hω',Pi.sub_apply,hω]

end Radial
open Radial
variable {Q : Square} {d : ℝ} {w : Wall}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}

lemma GaussianBox.cut_memLp (hg : GaussianBox w Q d μ X) (f : Weight) (a : ℝ) (ha : 0 < a) :
    MemLp (rwCut Q X d f a) 2 μ := by
  have := hg.1
  obtain ⟨C,hC⟩ := cut_bound Q d a f
  have hm : Measurable (rwCut Q X d f a) :=
    (measurable_pi_apply f).comp (hg.cut_meas ha).snd
  exact MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ (fun ω => hC (X ω)))

theorem GaussianBox.vertex_exists (hg : GaussianBox w Q d μ X) (hd : 0 < d) (hd1 : d < 1) :
    ∃ V, VertexLimit Q d μ X V := by
  have h (f : Weight) : ∃ G : Ω → ℂ, Measurable G ∧ MemLp G 2 μ ∧
      Tendsto (fun a => ∫ ω, ‖rwCut Q X d f a ω - G ω‖^2 ∂μ)
        (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨z,hz⟩ := weighted_limit hg hd hd1 f
    exact actual_limit _ (hg.cut_memLp f) hz
  choose V hV hM hL using h
  exact ⟨fun ω f => V f ω,Measurable.of_eval hV,fun f => ⟨hM f,hg.cut_memLp f,hL f⟩⟩

end Debye

#print axioms Debye.GaussianBox.vertex_exists
