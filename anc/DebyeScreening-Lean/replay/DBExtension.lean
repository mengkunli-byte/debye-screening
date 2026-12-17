import DBCylinder
import DBRatioBase

/-! # Exact preservation of mixing bounds on the local product σ-field -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye

variable {Ω ι κ : Type} [MeasurableSpace Ω] {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ}

/-- Extension principle with no loss in the supremum bound. The approximating
sequence need not have a common bound before clipping. -/
theorem extend_bounded_cylinders {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ i, Measurable (X i)) (P : (Ω → ℝ) → Prop)
    (initial : ∀ f, Cylinder X f → (∀ a, |f a| ≤ M) → P f)
    (stable : ∀ (u : ℕ → Ω → ℝ) (g : Ω → ℝ),
      (∀ n, P (u n)) → (∀ n, Measurable (u n)) → (∀ n a, |u n a| ≤ M) →
      (∀ a, Tendsto (fun n => u n a) atTop (𝓝 (g a))) → P g)
    (f : Ω → ℝ) (hf : Measurable[obsSpace X] f) (hB : ∀ a, |f a| ≤ M) : P f := by
  let clip (x : ℝ) := min M (max (-M) x)
  have hc : Continuous clip := by unfold clip; fun_prop
  have hclip : ∀ x, |clip x| ≤ M := fun x =>
    abs_le.mpr ⟨le_min (neg_le_self hM) (le_max_left _ _),min_le_left _ _⟩
  have e : (fun a => clip (f a)) = f := by
    ext a
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hB a)
    exact (show min M (max (-M) (f a)) = f a by rw [max_eq_right h₁,min_eq_right h₂])
  have hs := seqClosure_of_measurable hf
  rw [← e]
  clear hB hf e
  induction hs with
  | base h => exact initial _ (h.comp hc) fun a => hclip _
  | @limit u g hu h ih =>
    exact stable _ _ ih (fun n => hc.measurable.comp ((hu n).measurable hX))
      (fun _ _ => hclip _) (fun a => (hc.tendsto _).comp (h a))

theorem measurable_from_obs (hX : ∀ i, Measurable (X i)) {f : Ω → ℝ}
    (hf : Measurable[obsSpace X] f) : Measurable f :=
  (seqClosure_of_measurable hf).measurable hX

theorem uniformly_bounded_integral {F : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (hF : ∀ n, Measurable (F n))
    {M : ℝ} (hb : ∀ n a, |F n a| ≤ M)
    (h : ∀ a, Tendsto (fun n => F n a) atTop (𝓝 (f a))) :
    Tendsto (fun n => ∫ a, F n a ∂μ) atTop (𝓝 (∫ a, f a ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (hF n).aestronglyMeasurable) (integrable_const _)
    (fun n => Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hb n a)
    (Filter.Eventually.of_forall h)

theorem covar_tendsto_left {F : ℕ → Ω → ℝ} {f g : Ω → ℝ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (hg : Measurable g) {N : ℝ} (hg' : ∀ a, |g a| ≤ N)
    (hF : ∀ n, Measurable (F n)) {M : ℝ} (hb : ∀ n a, |F n a| ≤ M)
    (h : ∀ a, Tendsto (fun n => F n a) atTop (𝓝 (f a))) :
    Tendsto (fun n => covar μ (F n) g) atTop (𝓝 (covar μ f g)) := by
  have hp : ∀ n a, |F n a * g a| ≤ M * N := fun n a => by
    rw [abs_mul]
    exact mul_le_mul (hb _ _) (hg' _) (abs_nonneg _) ((abs_nonneg _).trans (hb n a))
  exact (uniformly_bounded_integral (F := fun n a => F n a * g a)
      (f := fun a => f a * g a) μ (fun n => (hF n).mul hg) hp
      (fun a => (h a).mul tendsto_const_nhds)).sub
    ((uniformly_bounded_integral μ hF hb h).mul tendsto_const_nhds)

theorem extend_covar_left (μ : Measure Ω) [IsFiniteMeasure μ] (hX : ∀ i, Measurable (X i))
    {M N B : ℝ} (hM : 0 ≤ M) {g : Ω → ℝ} (hg : Measurable g) (hg' : ∀ a, |g a| ≤ N)
    (init : ∀ f, Cylinder X f → (∀ a, |f a| ≤ M) → |covar μ f g| ≤ B)
    (f : Ω → ℝ) (hf : Measurable[obsSpace X] f) (hb : ∀ a, |f a| ≤ M) :
    |covar μ f g| ≤ B := by
  refine extend_bounded_cylinders hM hX (fun v => |covar μ v g| ≤ B) init ?_ f hf hb
  intro u v h hs hw ht
  exact le_of_tendsto (covar_tendsto_left μ hg hg' hs hw ht).abs
    (Filter.Eventually.of_forall h)

/-- There is no cardinality restriction on the collections X,Y. -/
theorem extend_covar (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    {M N B : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (init : ∀ f g, Cylinder X f → Cylinder Y g →
      (∀ a, |f a| ≤ M) → (∀ a, |g a| ≤ N) → |covar μ f g| ≤ B)
    (f g : Ω → ℝ) (hf : Measurable[obsSpace X] f) (hg : Measurable[obsSpace Y] g)
    (hb : ∀ a, |f a| ≤ M) (hc : ∀ a, |g a| ≤ N) :
    |covar μ f g| ≤ B := by
  refine extend_covar_left μ hX hM (measurable_from_obs hY hg) hc ?_ _ hf hb
  intro v hv hv'
  rw [covar_comm]
  refine extend_covar_left μ hY hN (hv.measurable hX) hv' ?_ _ hg hc
  intro w hw hw'
  rw [covar_comm]
  exact init _ _ hv hw hv' hw'

end Debye
