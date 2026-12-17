import DBTestLp
import DBRingPure
import DBCircleLimit
import DBUvUniform
import DBTiltMix

/-! Continuum mixed Fourier moments over all positive cutoffs, and a
uniform Lᵖ bound on their finite-configuration integrands. -/
open MeasureTheory Filter Topology Real Finset
noncomputable section
namespace Debye
open Grid Contour
variable {k l : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Probe → ℝ} {V : Ω → Weight → ℂ} {b : Wall} {q : Square} {d a p t : ℝ}

theorem GaussianBox.ring_power (hg : GaussianBox b q d μ X)
    (hd : 0 < d) (hp : 1 < p) (ht : d*p ≤ t) (ht1 : t < 1)
    (c : Fin l → ℝ) (f : Fin l → Test) (s : Fin k → Bool) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ),
      AEStronglyMeasurable (mixedRing μ X d a c f s) (cores q a k) ∧
      Integrable (fun y => ‖mixedRing μ X d a c f s y‖^p) (cores q a k) ∧
      (∫ y, ‖mixedRing μ X d a c f s y‖^p ∂cores q a k) ≤ C := by
  have := hg.1
  refine ⟨1+Onsager.coeff (uvCost d t p q) (d/t*p) (k+k),?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds q.pos)] with a ha hq
  have := cores_finite q a k
  have hm : Measurable (testPhase X c f) :=
    (show Continuous phase by unfold phase; fun_prop).measurable.comp
      (Finset.measurable_sum _ (fun i _ =>
        measurable_const.mul ((measurable_pi_apply (Probe.test (f i))).comp hg.2.1)))
  have hn (ω) : ‖testPhase X c f ω‖ = 1 := phase_norm _
  have hw : Measurable (Function.uncurry (ringPhase X d a s)) :=
    (measurable_const (a:=(a^(-d))^k)).smul (hg.circ_meas ha s)
  have hb (ω y) : ‖ringPhase X d a s ω y‖ ≤ ‖(a^(-d))^k‖ := by
    rw [ringPhase,norm_smul,phase_norm,mul_one]
  have hj := Testing.joint_meas μ hm hw
  refine ⟨hj.aestronglyMeasurable,
    Testing.rpow_int _ (zero_lt_one.trans hp) hj (Testing.joint_dom μ hn hb),?_⟩
  have h := (Testing.mixed μ (cores q a k) hp hm hn hw hb).trans
    (hg.ring_pure hd ha hq s (zero_lt_one.trans hp) ht ht1)
  unfold mixedRing
  have h₁ : ∀ t : ℝ, t ≤ 1+t^2 := fun t => by nlinarith [sq_nonneg (t-1)]
  exact (h₁ _).trans (add_le_add le_rfl h)

theorem GaussianBox.mixed_cut_all (hg : GaussianBox b q d μ X) (hv : VertexLimit q d μ X V)
    (hu : UniformVertexExp (fun ε => cutLaw q d ε μ X) (𝓝[>] 0)) :
    Grid.MixedLimit (𝓝[>] (0:ℝ)) (fun ε => cutLaw q d ε μ X) (μ.map (rawSample X V)) := by
  let r (a : ℝ) := if 0 < a then a else 1
  have hr : Tendsto r (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_id.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    simp only [id,r,ite_eq_left hε]
  have hp : ∀ a, IsProbabilityMeasure (cutLaw q d (r a) μ X) :=
    fun _ => hg.cut_prob (by unfold r; split <;> linarith)
  have := hg.raw_prob hv
  have hj : JointAlong (𝓝[>] (0:ℝ)) (fun a => cutLaw q d (r a) μ X) (μ.map (rawSample X V)) .D :=
    fun m n f w h G hc hb => (hg.joint_cut hv m n f w h G hc hb).comp hr
  have hu' : UniformVertexExp (fun a => cutLaw q d (r a) μ X) (𝓝[>] 0) := by
    intro w t ht
    obtain ⟨C,hC⟩ := hu w t ht
    exact ⟨C,hr.eventually hC⟩
  intro m n c f s w
  refine (hj.mixed hu' m n c f s w (Or.inl rfl)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  simp only [r,ite_eq_left hε]

end Debye
