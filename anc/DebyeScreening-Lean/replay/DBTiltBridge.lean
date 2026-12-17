import DBTiltMix
import DBWeight
import DBMeshLaw

/-! # Mesh-to-continuum bridge with a single fixed activation weight
Take one envelope, equal to one on the target vessel and every rounded
vessel. Different test functions on its outer collar are equivalent in
the continuum by the definition of the vertex L² limit. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye
variable {Ω : Type} [MeasurableSpace Ω] {Y : Type*} [MeasurableSpace Y]

lemma tilted_map_eq (μ : Measure Ω) {f : Ω → Y} (hf : Measurable f)
    {g : Y → ℝ} (hg : Measurable g) :
    (μ.map f).tilted g = (μ.tilted (g ∘ f)).map f := by
  ext s hs
  rw [Measure.map_apply hf hs, tilted_apply_eq_ofReal_integral' _ hs,
    tilted_apply_eq_ofReal_integral' _ (hf hs),
    setIntegral_map hs (hg.exp.div_const _).aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable hg.exp.aestronglyMeasurable]
  rfl

variable {q : Square} {d z Z : ℝ} {b : Wall} {μ : Measure Ω}
  {X : Ω → Probe → ℝ} {V : Ω → Weight → ℂ}

theorem VertexLimit.local_eq (hv : VertexLimit q d μ X V)
    {w u : Weight} (h : ∀ y ∈ q.inside, w y = u y) :
    (fun x => V x w) =ᵐ[μ] (fun x => V x u) := by
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), Marks.probeAt hv w ε = Marks.probeAt hv u ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hp : 0 < ε := hε
    have hr (x : Ω) : regularized q d ε w (X x) = regularized q d ε u (X x) := by
      have hmeas : MeasurableSet (q.core ε) :=
        (isOpen_lt (by fun_prop) continuous_const).measurableSet
      unfold regularized
      congr 1
      apply setIntegral_congr_fun hmeas
      intro y hy
      change ‖y-q.center‖+ε < q.radius at hy
      simp only [h y (show ‖y-q.center‖ < q.radius by linarith)]
    simp only [Marks.probeAt, dite_eq_left hp]
    exact Lp.ext (MemLp.coeFn_toLp _ |>.trans <|
      (show (fun x => regularized q d ε w (X x)) =ᵐ[μ] (fun x => regularized q d ε u (X x)) from Eventually.of_forall hr).trans (MemLp.coeFn_toLp _).symm)
  have hl := tendsto_nhds_unique ((Marks.probeAt_tendsto hv w).congr' he)
    (Marks.probeAt_tendsto hv u)
  refine (hv.2 w).1.coeFn_toLp.symm.trans ?_
  rw [hl]
  exact (hv.2 u).1.coeFn_toLp

def collar (q : Square) : Square := ⟨q.center, q.radius+1, by linarith [q.pos]⟩

lemma collar_agrees (q : Square) (x : Plane) (hx : x ∈ q.inside) :
    (collar q).window x = q.window x := by
  have hc : x ∈ (collar q).inside :=
    lt_trans (show ‖x-q.center‖ < q.radius from hx) (lt_add_one _)
  simp [Square.window, hc, hx]

lemma raw_meas {X : Ω → Probe → ℝ} (hg : GaussianBox b q d μ X) (hv : VertexLimit q d μ X V) :
    Measurable (rawSample X V) :=
  (Measurable.of_eval fun f => (measurable_pi_apply (Probe.test f)).comp hg.2.1).prodMk hv.1

variable {ν : Law}

theorem FiniteLaw.activate (h : FiniteLaw d 0 b q ν Z) (he : HasVertexExp ν) (z : ℝ) :
    FiniteLaw d z b q (ν.tilted (perturbVertex z (collar q).window))
      (∫ a, Real.exp (perturbVertex z (collar q).window a) ∂ν) := by
  obtain ⟨Ω,mΩ,μ,X,V,hg,hv,_,_,rfl⟩ := h
  have := hg.1
  have h0 : logTilt q 0 V = 0 := by ext; simp [logTilt]
  have hm := raw_meas hg hv
  rw [h0, tilted_zero] at he ⊢
  let F := perturbVertex z (collar q).window
  have hf : Measurable F := perturbVertex_meas _ _
  have hh : F ∘ rawSample X V =ᵐ[μ] logTilt q z V := by
    filter_upwards [hv.local_eq (collar_agrees q)] with x hx
    exact congrArg (fun y : ℂ => z*y.re) hx
  have hint := he.int_exp z (collar q).window
  rw [integrable_map_measure hf.exp.aestronglyMeasurable hm.aemeasurable] at hint
  refine ⟨Ω,mΩ,μ,X,V,hg,hv,hint.congr (hh.mono (fun _ e => congrArg Real.exp e)),?_,?_⟩
  · rw [integral_map hm.aemeasurable hf.exp.aestronglyMeasurable]
    exact integral_congr_ae (hh.mono fun _ e => congrArg Real.exp e)
  · exact (tilted_map_eq μ hm hf).trans (congrArg (fun ρ => ρ.map (rawSample X V))
      (tilted_congr hh))

namespace Grid

theorem mesh_tilt {N : ℕ} (hn : 0 < N) (hd : 0 < d) (z bK : ℝ) (q : Square) :
    (dirichlet d 0 bK q N).tilted (perturbVertex z (collar q).window) =
      dirichlet d z bK q N := by
  have ha : 0 < mesh N := by unfold mesh; positivity
  have hs (i : Site (order q N)) (y : Plane) (hy : y ∈ cell q.center (mesh N) i) :
      (collar q).window y = 1 := by
    have hi : y ∈ (collar q).inside := by
      have h := cell_subset q hn i (a:=y) (by simpa [mesh] using hy)
      change ‖y-q.center‖ < q.radius + 1
      change ‖y-q.center‖ < q.radius + 1 / (N:ℝ) at h
      exact h.trans_le (add_le_add_right (one_div_le_one_div_of_le zero_lt_one
        (show (1:ℝ) ≤ N by exact_mod_cast hn)) _ |>.trans (by simp))
    simp [Square.window, hi]
  unfold dirichlet
  rw [tilted_map_eq _ (sample_measurable _ _ _ _) (perturbVertex_meas _ _),
    show act d 0 bK (mesh N) = 0 by simp [act]]
  exact congrArg (fun ρ => Measure.map (sample q.center (mesh N) d bK) ρ)
    (law_tilt q.center ha d bK z 0 .D hd le_rfl (Or.inl rfl) _ hs)

lemma exp_at_mesh (n : ℕ) {ρ : Measure (Heights n)} [IsProbabilityMeasure ρ]
    (o : Plane) (a d bK : ℝ) :
    HasVertexExp (ρ.map (sample o a d bK)) := by
  intro w t _
  have hm := sample_measurable (n := n) o a d bK
  have hf : Measurable (fun x : Sample => Real.exp (t * ‖x.2 w‖)) :=
    (measurable_const.mul (absoluteMark_meas w)).exp
  rw [integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable]
  let B (i : Site n) := ‖amplitude d bK a‖ * ‖∫ y in cell o a i, w y‖
  have hb (x : Heights n) : ‖mark o a d bK x w‖ ≤ ∑ i : Site n, B i := by
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun i _ => by simp [B,phase_norm]
  refine (integrable_const (Real.exp (|t| * ∑ i : Site n, B i))).mono'
    (hf.comp hm).aestronglyMeasurable ?_
  filter_upwards with x
  change ‖Real.exp (t * ‖mark o a d bK x w‖)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact mul_le_mul (le_abs_self _) (hb x) (norm_nonneg _) (abs_nonneg _)

theorem dirichlet_has_exp (hd : 0 < d) (z bK : ℝ) (q : Square) (N : ℕ) :
    HasVertexExp (dirichlet d z bK q N) := by
  have := (real_law (order q N) d (act d z bK (mesh N)) 0 .D hd le_rfl (Or.inl rfl)).2.1
  exact exp_at_mesh _ _ _ _ _


theorem activate_dirichlet {bK : ℝ} {q : Square} {Z : ℝ} {μ : Law}
    (hd : 0 < d) (h : FiniteLaw d 0 .D q μ Z) (he : HasVertexExp μ)
    (hl : MixedLimit atTop (dirichlet d 0 bK q) μ)
    (hu : UniformVertexExp (dirichlet d 0 bK q) atTop) (z : ℝ) :
    ∃ ν Z', FiniteLaw d z .D q ν Z' ∧ HasVertexExp ν ∧
      MixedLimit atTop (dirichlet d z bK q) ν ∧
      UniformVertexExp (dirichlet d z bK q) atTop ∧
      Tendsto (fun N => ∫ a, Real.exp (perturbVertex z (collar q).window a)
        ∂dirichlet d 0 bK q N) atTop (𝓝 Z') := by
  have := h.normalized.2
  have : ∀ N, IsProbabilityMeasure (dirichlet d 0 bK q N) := dirichlet_prob hd 0 bK q
  have hv := dirichlet_has_exp hd 0 bK q
  obtain ⟨hl',he',hu'⟩ := hl.tilt z (collar q).window he hv hu
  refine ⟨_,_,h.activate he z,he',?_,?_,hl.normalizer z (collar q).window he hv hu⟩
  · intro m k c f s w
    refine (hl' c f s w).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [mesh_tilt hN hd]
  · intro w t ht
    obtain ⟨C,hC⟩ := hu' w t ht
    refine ⟨C,?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ),hC] with N hN hC'
    rwa [mesh_tilt hN hd] at hC'

end Grid
end Debye

