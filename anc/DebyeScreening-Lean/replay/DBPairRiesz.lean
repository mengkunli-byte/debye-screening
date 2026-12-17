import DBPairParts
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # One common local limit of the rectangle kernels

Pass to the weak topology after a strictly positive continuous damping;
the same limit is tested against all bounded Borel probes in compact sets. -/
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Debye.Pair
abbrev Hilb := Lp ℂ 2 (volume : Measure Space)
abbrev cofinal : Filter Gen := Ultrafilter.of (atTop : Filter Gen)

theorem weak (f : Gen → Hilb) (B : ℝ) (hb : ∀ I, ‖f I‖ ≤ B) :
    ∃ g : Hilb, ∀ ψ : Hilb,
      Tendsto (fun I => inner ℂ (f I) ψ) cofinal (𝓝 (inner ℂ g ψ)) := by
  let Y (I : Gen) := StrongDual.toWeakDual (InnerProductSpace.toDual ℂ Hilb (f I))
  have h := WeakDual.isCompact_closedBall (0 : StrongDual ℂ Hilb) B
  have hi : ∀ I, Y I ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ Hilb) B := by
    intro I
    change InnerProductSpace.toDual ℂ Hilb (f I) ∈ Metric.closedBall (0 : StrongDual ℂ Hilb) B
    rw [Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map]
    exact hb I
  obtain ⟨L,_,hL⟩ := h.ultrafilter_le_nhds
    ((Ultrafilter.of (atTop : Filter Gen)).map Y) (le_principal_iff.2 (by
      rw [Ultrafilter.coe_map,mem_map]
      exact Eventually.of_forall hi))
  have hY : Tendsto Y cofinal (𝓝 L) := hL
  obtain ⟨g,hg⟩ := (InnerProductSpace.toDual ℂ Hilb).surjective (WeakDual.toStrongDual L)
  refine ⟨g,fun ψ => ?_⟩
  have hh := ((WeakDual.eval_continuous ψ).tendsto L).comp hY
  change Tendsto _ cofinal (𝓝 (WeakDual.toStrongDual L ψ)) at hh
  rw [← hg] at hh
  exact hh

private def gauss (x : ℝ) := Real.exp (-(1:ℝ) * x ^ 2)
private def g₂ (x : Plane) := gauss x.1 * gauss x.2
private def g₄ (x : Space) := g₂ x.1 * g₂ x.2

private lemma integrable_g : MemLp g₄ 2 := by
  have hg : Integrable gauss := integrable_exp_neg_mul_sq one_pos
  have hg₂ : Integrable g₂ := hg.mul_prod hg
  have hi : Integrable g₄ := hg₂.mul_prod hg₂
  refine (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).2 ?_
  refine hi.mono' ?_ ?_
  · have hc : Continuous g₄ := by unfold g₄ g₂ gauss; fun_prop
    exact (hc.norm.pow 2).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  have h₀ : 0 ≤ g₄ x := by unfold g₄ g₂ gauss; positivity
  have he (t : ℝ) : gauss t ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
  have he₂ (t : Plane) : g₂ t ≤ 1 :=
    (mul_le_mul_of_nonneg_right (he t.1) (show 0 ≤ gauss t.2 from (Real.exp_pos _).le)).trans (by simpa using he t.2)
  have he₄ : g₄ x ≤ 1 := (mul_le_mul_of_nonneg_right (he₂ x.1) (show 0 ≤ g₂ x.2 by unfold g₂ gauss; positivity)).trans (by simpa using he₂ x.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs, abs_of_nonneg h₀]
  nlinarith

theorem damping {C c : ℝ} (hc : 0 < C) {F : Gen → Space → ℂ}
    (hm : ∀ I, Measurable (F I)) (hb : ∀ I z, ‖F I z‖ ≤ envelope C c z) :
    ∃ (p : Space → ℝ) (f : Gen → Hilb) (B : ℝ), Continuous p ∧ (∀ z, 0 < p z) ∧
      (∀ I, ‖f I‖ ≤ B) ∧ ∀ I, ∀ᵐ z, f I z = conj ((p z : ℂ) * F I z) := by
  let p (z : Space) := g₄ z / (1 + envelope C c z)
  have hp : Continuous p := by
    have hc₀ : Continuous g₄ := by unfold g₄ g₂ gauss; fun_prop
    exact hc₀.div (continuous_const.add (envelope_cont C c)) fun z => by
      unfold envelope; positivity
  have hp₀ (z : Space) : 0 < p z := by unfold p g₄ g₂ gauss envelope; positivity
  let v (I : Gen) (z : Space) := conj ((p z : ℂ) * F I z)
  have hv (I : Gen) (z : Space) : ‖v I z‖ ≤ ‖g₄ z‖ := by
    have h₀ : 0 ≤ g₄ z := by unfold g₄ g₂ gauss; positivity
    dsimp [v]
    rw [Complex.norm_conj,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp₀ z),
        abs_of_nonneg h₀]
    apply (mul_le_mul_of_nonneg_left (hb I z) (hp₀ z).le).trans
    dsimp [p]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by unfold envelope; positivity)).2 (by nlinarith)
  have hi (I : Gen) : MemLp (v I) 2 :=
    integrable_g.mono ((Complex.continuous_conj.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hp.measurable).mul (hm I))).aestronglyMeasurable)
      (Eventually.of_forall (hv I))
  refine ⟨p,fun I => (hi I).toLp _, ‖integrable_g.toLp _‖,hp,hp₀,?_,fun I => (hi I).coeFn_toLp⟩
  intro I
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(hi I).coeFn_toLp, integrable_g.coeFn_toLp] with z hz hy
  rw [hz,hy]
  exact hv I z

def LocalWeak (F : Gen → Space → ℂ) (ρ : Space → ℂ) :=
  Measurable ρ ∧ ∀ K : Set Space, IsCompact K → IntegrableOn ρ K ∧
    ∀ S : Set Space, S ⊆ K → MeasurableSet S →
    ∀ J : Space → ℂ, Measurable J → (∀ z, ‖J z‖ ≤ 1) →
      Tendsto (fun I => ∫ z in S, J z * F I z) cofinal (𝓝 (∫ z in S, J z * ρ z))

lemma local_weak {C c : ℝ} (hc : 0 < C) {F : Gen → Space → ℂ}
    (hm : ∀ I, Measurable (F I)) (hb : ∀ I z, ‖F I z‖ ≤ envelope C c z) :
    ∃ ρ, LocalWeak F ρ := by
  obtain ⟨p,f,B,hp,hp₀,hB,hf⟩ := damping hc hm hb
  obtain ⟨g,hg⟩ := weak f B hB
  let v (z : Space) := (p z : ℂ)⁻¹
  have hv : Continuous v :=
    (Complex.continuous_ofReal.comp hp).inv₀ (fun z => Complex.ofReal_ne_zero.2 (hp₀ z).ne')
  let ρ (z : Space) := v z * conj (g z)
  refine ⟨ρ,hv.measurable.mul (Complex.continuous_conj.measurable.comp
    (Lp.stronglyMeasurable g).measurable),fun K hK => ?_⟩
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hv.continuousOn
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  constructor
  · have hgi : Integrable (fun z => conj (g z)) (volume.restrict K) := by
      exact ((Lp.memLp g).restrict K).integrable (by norm_num) |>.norm.mono'
        ((Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable)
        (Eventually.of_forall fun z => by simp)
    exact hgi.bdd_mul hv.aestronglyMeasurable ((ae_restrict_mem hK.measurableSet).mono hM)
  intro S hs hsm J hj hj₀
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.2 (lt_of_le_of_lt (measure_mono hs) hK.measure_lt_top).ne
  let u := S.indicator (fun z => J z * v z)
  have hu : MemLp u 2 := by
    apply (memLp_indicator_iff_restrict hsm).2
    apply MemLp.of_bound (hj.mul hv.measurable).aestronglyMeasurable M
    filter_upwards [ae_restrict_mem hsm] with z hz
    rw [Pi.mul_apply,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hj₀ z)).trans (hM z (hs hz))
  let ψ := hu.toLp u
  have hψ (k : Hilb) : inner ℂ k ψ = ∫ z in S, J z * (v z * conj (k z)) := by
    rw [L2.inner_def, ← integral_indicator hsm]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with z hz
    change ψ z = u z at hz
    rw [RCLike.inner_apply,hz]
    by_cases h : z ∈ S <;> simp [u,h,mul_assoc]
  have hlim := hg ψ
  rw [hψ g] at hlim
  refine hlim.congr' (Eventually.of_forall fun I => ?_)
  rw [hψ]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hf I)] with z hz
  rw [hz,starRingEnd_self_apply]
  dsimp only [v]
  rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (hp₀ z).ne')]

end Debye.Pair
