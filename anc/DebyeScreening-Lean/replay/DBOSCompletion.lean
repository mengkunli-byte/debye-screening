import DBOSHermitian
/-! # The OS Hilbert completion
We complete the actual space of finite cylinder functions with its possibly
degenerate positive form. In particular, no faithfulness is assumed. -/
open MeasureTheory UniformSpace
noncomputable section
namespace Debye.OS

def shifted (t : ℝ) (ht : 0 ≤ t) : Pre →ₗ[ℂ] Pre where
  toFun f := ⟨f.1 ∘ shift t, Cylinder.translated f.2 t ht⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem norm_inner' {H : Type} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : ‖inner ℂ x x‖ = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow]; simp

private theorem build_dense {V : Type} [SeminormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : ℝ → V →ₗ[ℂ] V) (hb : ∀ s (x : V), ‖T s x‖ ≤ 1 * ‖x‖) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (i : V →ₗ[ℂ] H) (U : ℝ → H →L[ℂ] H),
      DenseRange i ∧ (∀ f g : V, inner ℂ (i f) (i g) = inner ℂ f g) ∧
      (∀ t : ℝ, ∀ f : V, U t (i f) = i (T t f)) := by
  let A (t : ℝ) := (T t).mkContinuous 1 (hb t)
  refine ⟨Completion V, inferInstance, inferInstance, inferInstance,
    Completion.toComplₗᵢ.toLinearMap, fun t => (A t).completion,
    Completion.denseRange_coe, fun f g => Completion.inner_coe f g, ?_⟩
  exact fun t f => ContinuousLinearMap.completion_apply_coe (A t) f

set_option maxHeartbeats 700000 in
theorem build_completion {μ : Law} [IsProbabilityMeasure μ] (hp : RP μ) (hs : Stationary μ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (i : Pre →ₗ[ℂ] H) (U : ℝ → H →L[ℂ] H),
      DenseRange i ∧ (∀ f g : Pre, inner ℂ (i f) (i g) = bracket μ f.1 g.1) ∧
      (∀ t : ℝ, ∀ ht : 0 ≤ t, ∀ f : Pre, U t (i f) = i (shifted t ht f)) := by
  let inst : PreInnerProductSpace.Core ℂ Pre := reflectedCore hp
  let : SeminormedAddCommGroup Pre :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ Pre := InnerProductSpace.ofCore inst
  have hbound (t : ℝ) (ht : 0 ≤ t) (f : Pre) : ‖shifted t ht f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg f)
    rw [← norm_inner', ← norm_inner']
    exact raw_contraction hp hs f.2 t ht
  obtain ⟨H,hN,hI,hC,i,U,hD,hinner,hT⟩ := build_dense
    (V := Pre) (fun t => shifted (max t 0) (le_max_right _ _))
      (fun t => hbound (max t 0) (le_max_right _ _))
  refine ⟨H,hN,hI,hC,i,U,hD,hinner,?_⟩
  intro t ht f
  rw [hT]
  apply congrArg i
  apply Subtype.ext
  change f.1 ∘ shift (max t 0) = f.1 ∘ shift t
  rw [max_eq_left ht]

variable {μ : Law} [IsProbabilityMeasure μ]
         {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
         {i : Pre →ₗ[ℂ] H} {U : ℝ → H →L[ℂ] H}

omit [IsProbabilityMeasure μ] in
theorem translated_flow (hs : Stationary μ) (hd : DenseRange i)
    (hi : ∀ f g : Pre, inner ℂ (i f) (i g) = bracket μ f.1 g.1)
    (ht : ∀ t : ℝ, ∀ h : 0 ≤ t, ∀ f : Pre, U t (i f) = i (shifted t h f)) :
    SymmetricFlow U := by
  constructor
  · intro x
    refine hd.induction_on (p := fun y => U 0 y = y) x
      (isClosed_eq (U 0).continuous continuous_id) ?_
    intro f
    rw [ht 0 le_rfl]
    apply congrArg i
    ext h
    change f.1 (shift 0 h) = _
    rw [shift_zero]
  · intro r s hr hs x
    refine hd.induction_on (p := fun y => U (r+s) y = U r (U s y)) x
      (isClosed_eq (U (r+s)).continuous ((U r).continuous.comp (U s).continuous)) ?_
    intro f
    rw [ht (r+s) (by positivity), ht s hs, ht r hr]
    apply congrArg i
    apply Subtype.ext
    funext h
    change f.1 (shift (r+s) h) = f.1 (shift s (shift r h))
    rw [add_comm,shift_add]
  · intro r hr x y
    refine hd.induction_on₂ (p := fun a b => inner ℂ (U r a) b = inner ℂ a (U r b))
      (isClosed_eq (((U r).continuous.comp continuous_fst).inner continuous_snd)
        (continuous_fst.inner ((U r).continuous.comp continuous_snd))) ?_ x y
    intro f g
    rw [ht r hr, ht r hr, hi, hi]
    have h := bracket_shift hs (show Cylinder f.1 from f.2)
       (show Cylinder g.1 from g.2) r 0
    have he : g.1 ∘ shift 0 = g.1 := funext fun x => congrArg g.1 (shift_zero x)
    rw [he, add_zero] at h
    exact h

theorem flow_bound (hp : RP μ) (hs : Stationary μ) (hd : DenseRange i)
    (hi : ∀ f g : Pre, inner ℂ (i f) (i g) = bracket μ f.1 g.1)
    (ht : ∀ t : ℝ, ∀ h : 0 ≤ t, ∀ f : Pre, U t (i f) = i (shifted t h f)) :
    ∀ t : ℝ, 0 ≤ t → ∀ x, ‖U t x‖ ≤ ‖x‖ ∧ 0 ≤ (inner ℂ x (U t x)).re := by
  intro t h x
  constructor
  · refine hd.induction_on (p := fun y => ‖U t y‖ ≤ ‖y‖) x
      (isClosed_le (U t).continuous.norm continuous_norm) ?_
    intro f
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← norm_inner', ← norm_inner', ht t h, hi, hi]
    exact raw_contraction hp hs f.2 t h
  · have hh := translated_flow hs hd hi ht
    have he : U t x = U (t/2) (U (t/2) x) := by
      simpa only [add_halves] using hh.add (t/2) (t/2) (by positivity) (by positivity) x
    rw [he, ← hh.symm _ (by positivity), inner_self_eq_norm_sq_to_K]
    simp [pow_two]
    positivity

omit [IsProbabilityMeasure μ] in
theorem flow_continuous (hs : Stationary μ) (hd : DenseRange i)
    (hi : ∀ f g : Pre, inner ℂ (i f) (i g) = bracket μ f.1 g.1)
    (ht : ∀ t : ℝ, ∀ h : 0 ≤ t, ∀ f : Pre, U t (i f) = i (shifted t h f))
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ x, ‖U t x‖ ≤ ‖x‖)
    (hc : ∀ F, Cylinder F → Continuous (fun t : ℝ => bracket μ F (F ∘ shift t))) :
    ∀ x : H, ContinuousOn (fun t => U t x) (Set.Ici 0) := by
  have he (f : Pre) (s t : ℝ) (hs' : 0 ≤ s) (ht' : 0 ≤ t) :
      inner ℂ (U s (i f)) (U t (i f)) = bracket μ f.1 (f.1 ∘ shift (s+t)) := by
    rw [ht s hs', ht t ht', hi]
    exact bracket_shift hs f.2 f.2 s t
  have hj (f : Pre) (s : ℝ) (hs' : 0 ≤ s) :
      ContinuousOn (fun t => dist (U t (i f)) (U s (i f))) (Set.Ici 0) := by
    let q := fun t => (bracket μ f.1 (f.1 ∘ shift t)).re
    have hq : Continuous q := Complex.continuous_re.comp (hc f.1 f.2)
    let r := fun t : ℝ => q (t+t) - 2 * q (t+s) + q (s+s)
    have hr : Continuous r :=
      ((hq.comp (continuous_id.add continuous_id)).sub
        (continuous_const.mul (hq.comp (continuous_id.add continuous_const)))).add continuous_const
    refine hr.sqrt.continuousOn.congr ?_
    intro t ht'
    have hsq : dist (U t (i f)) (U s (i f)) ^ 2 = r t := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
          ← inner_self_eq_norm_sq (𝕜 := ℂ) (U s _), he f t t ht' ht', he f t s ht' hs',
          he f s s hs' hs']
      rfl
    dsimp only
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  have hl (t : ℝ) (h : 0 ≤ t) (x y : H) : dist (U t x) (U t y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hb t h _
  intro x
  rw [Metric.continuousOn_iff]
  intro t h ε hε
  obtain ⟨f,hf⟩ := Metric.denseRange_iff.mp hd x (ε/3) (by positivity)
  obtain ⟨δ,hδ,hfc⟩ := Metric.continuousOn_iff.mp (hj f t h) t h (ε/3) (by positivity)
  refine ⟨δ,hδ,fun s hs' hst => ?_⟩
  have hm := hfc s hs' hst
  rw [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hm
  exact lt_of_le_of_lt (dist_triangle4_right (U s x) (U t x) (U s (i f)) (U t (i f)))
    (by linarith [hl s hs' x (i f), hl t h x (i f)])

def vacuum : Pre := ⟨fun _ => 1, cylinder_const 1⟩

section
open Classical in
def asPre (F : Functional) : Pre := if h : Cylinder F then ⟨F,h⟩ else 0

theorem asPre_coe (f : Pre) : asPre f.1 = f := by
  rw [asPre, dite_eq_left (show Cylinder f.1 from f.2)]

omit [IsProbabilityMeasure μ] in
theorem mean_inner (hi : ∀ f g : Pre, inner ℂ (i f) (i g) = bracket μ f.1 g.1)
    (f : Pre) : inner ℂ (i vacuum) (i f) = ∫ a, f.1 a.1 ∂μ := by
  simp only [hi, vacuum, bracket, map_one, one_mul]

omit [IsProbabilityMeasure μ] in
theorem dense_zero_mean (hd : DenseRange i)
    (hi : ∀ f g : Pre, inner ℂ (i f) (i g) = bracket μ f.1 g.1)
    (hv : inner ℂ (i vacuum) (i vacuum) = 1)
    (x : H) (hx : inner ℂ (i vacuum) x = 0) :
    x ∈ closure (i '' {f : Pre | (∫ a, f.1 a.1 ∂μ) = 0}) := by
  let P : H → H := fun y => y - inner ℂ (i vacuum) y • i vacuum
  have hp : Continuous P := continuous_id.sub
    ((continuous_const.inner continuous_id).smul continuous_const)
  have he := mem_closure_image hp.continuousAt (hd x)
  rw [show P x = x by simp [P,hx]] at he
  refine closure_mono ?_ he
  rintro _ ⟨_,⟨f,rfl⟩,rfl⟩
  refine ⟨f - inner ℂ (i vacuum) (i f) • vacuum, ?_, ?_⟩
  · change (∫ a, (f - inner ℂ (i vacuum) (i f) • vacuum : Pre).1 a.1 ∂μ) = 0
    rw [← mean_inner hi, map_sub, map_smul, inner_sub_right, inner_smul_right,
      hv, mul_one, sub_self]
  · simp [P]
end

set_option maxHeartbeats 800000 in
/-- The full reflected Hilbert space and its gapped semigroup.
The hypotheses are on raw expectations, not on a pre-existing Hilbert space. -/
theorem hilbert_of_law (hp : RP μ) (hs : Stationary μ) {c : ℝ} (hc : 0 < c)
    (hcont : ∀ F, Cylinder F → Continuous (fun t:ℝ => bracket μ F (F ∘ shift t)))
    (hg : ∀ F, Cylinder F → (∫a, F a.1 ∂μ) = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖bracket μ F (F ∘ shift t)‖ ≤ ‖bracket μ F F‖ * Real.exp (-c*t)) :
    HilbertGap μ c := by
  obtain ⟨H,hN,hI,hC,j,V,hD,hinner,hT⟩ := build_completion hp hs
  have hf := translated_flow hs hD hinner hT
  have hb := flow_bound hp hs hD hinner hT
  have he := flow_continuous hs hD hinner hT (fun t ht x => (hb t ht x).1) hcont
  let ι := fun F => j (asPre F)
  have hr (F : Functional) (hF : Cylinder F) : ι F = j ⟨F,hF⟩ :=
    congrArg j (asPre_coe ⟨F,hF⟩)
  refine ⟨H,hN,hI,hC,ι,V,?_,?_,?_,hf,he,hb,?_⟩
  · intro x
    refine closure_mono ?_ (hD x)
    rintro _ ⟨f,rfl⟩
    exact ⟨f.1, f.2, congrArg j (asPre_coe f)⟩
  · intro F G hF hG
    rw [hr F hF,hr G hG,hinner]
  · intro F hF t ht
    rw [hr F hF,hr _ (hF.translated t ht),hT _ ht]; rfl
  dsimp only
  rw [hr _ (cylinder_const 1)]
  have hv : inner ℂ (j vacuum) (j vacuum) = 1 := by
    rw [mean_inner hinner]; simp [vacuum]
  have hfix (t : ℝ) (ht : 0 ≤ t) : V t (j vacuum) = j vacuum := by rw [hT t ht]; rfl
  let S := j '' {f : Pre | (∫ a, f.1 a.1 ∂μ) = 0}
  have hS (x) (hx : x ∈ S) :
      ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖inner ℂ x (V t x)‖ ≤ C * Real.exp (-c*t) := by
    obtain ⟨f,hf,rfl⟩ := hx
    refine ⟨‖bracket μ f.1 f.1‖, fun u hu => ?_⟩
    rw [hT u hu,hinner]
    exact hg f.1 f.2 hf u hu
  have hZ := dense_zero_mean hD hinner hv
  exact ⟨hv,hfix, fun t ht x hx => semigroup_gap hf S c hS t ht x (hZ x hx),
    fun t ht => vacuum_simple hf S c hc hS _ hv t ht (hfix t ht.le) hZ,
    no_kernel hf (fun x => he x 0 (show (0 : ℝ) ≤ 0 from le_rfl))⟩

end Debye.OS
