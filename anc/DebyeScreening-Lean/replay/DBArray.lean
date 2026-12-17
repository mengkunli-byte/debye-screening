import DBProjection
import DBLevy

/-!
# Finite-probe weak compactness with a single limit on the entire sample space

No countability hypothesis is imposed on the family of real or complex
probes. Every finite array is projected from the same Kolmogorov limit.
-/
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
noncomputable section
namespace Debye.Extension

variable {ι α : Type} {l : Filter α} {v : α → Measure (ι → ℝ)}
  [∀ j, IsProbabilityMeasure (v j)] {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

theorem restrict_integral (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (I : Finset ι)
    (G : (I → ℝ) → ℝ) (hg : Continuous G) :
    (∫ x, G x ∂(restrictProb μ I : Measure (I → ℝ))) = ∫ x, G (I.restrict x) ∂μ := by
  exact integral_map (Finset.measurable_restrict I).aemeasurable hg.aestronglyMeasurable

theorem array_restrict
    (h : ∀ I : Finset ι, Tendsto (fun i => restrictProb (v i) I) l (𝓝 (restrictProb μ I)))
    (I : Finset ι) (G : (I → ℝ) → ℝ) (hG : Continuous G) (hb : ∃ C, ∀ x, |G x| ≤ C) :
    Tendsto (fun i => ∫ x, G (I.restrict x) ∂v i) l (𝓝 (∫ x, G (I.restrict x) ∂μ)) := by
  obtain ⟨C,hC⟩ := hb
  let g : BoundedContinuousFunction (I → ℝ) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨G,hG⟩ (C+C)
      (by intro x y; rw [Real.dist_eq]; exact (abs_sub _ _).trans (add_le_add (hC _) (hC _)))
  have H := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (h I) g
  change Tendsto (fun i => ∫ x, G x ∂(restrictProb (v i) I : Measure (I → ℝ))) l
    (𝓝 (∫ x, G x ∂(restrictProb μ I : Measure (I → ℝ)))) at H
  simpa only [restrict_integral _ _ _ hG] using H

theorem array_select
    (h : ∀ I : Finset ι, Tendsto (fun i => restrictProb (v i) I) l (𝓝 (restrictProb μ I)))
    {κ : Type} [Fintype κ] (s : κ → ι)
    (G : (κ → ℝ) → ℝ) (hG : Continuous G) (hb : ∃ C, ∀ x, |G x| ≤ C) :
    Tendsto (fun i => ∫ x, G (x ∘ s) ∂v i) l (𝓝 (∫ x, G (x ∘ s) ∂μ)) := by
  let I := Finset.univ.image s
  let p := fun k => (⟨s k,Finset.mem_image_of_mem s (Finset.mem_univ k)⟩ : I)
  obtain ⟨C,hC⟩ := hb
  exact array_restrict h I (fun x => G (x ∘ p))
    (hG.comp (continuous_pi fun i => continuous_apply _)) ⟨C,fun x => hC _⟩

abbrev Coord := Test ⊕ Weight ⊕ Weight
abbrev ArraySpace := Coord → ℝ

def encode (a : Sample) : ArraySpace :=
  Sum.elim a.1 (Sum.elim (fun w => (a.2 w).re) (fun w => (a.2 w).im))

def decode (x : ArraySpace) : Sample :=
  (fun i => x (.inl i), fun i => (x (.inr (.inl i)) : ℂ) + x (.inr (.inr i)) * Complex.I)

theorem encode_meas : Measurable encode := by
  apply Measurable.of_eval
  rintro (f|w|w)
  · exact measurable_eval f
  · exact Complex.measurable_re.comp ((measurable_pi_apply w).comp measurable_snd)
  · exact Complex.measurable_im.comp ((measurable_pi_apply w).comp measurable_snd)

theorem decode_meas : Measurable decode := by
  unfold decode; fun_prop

@[simp] theorem decode_encode (a : Sample) : decode (encode a) = a := by
  exact Prod.ext rfl (funext fun i => Complex.re_add_im (a.2 i))

def probes {n m : ℕ} (f : Fin n → Test) (w : Fin m → Weight) : View.Index n m → Coord :=
  Sum.elim (Sum.inl ∘ f) (Sum.elim (Sum.inr ∘ Sum.inl ∘ w) (Sum.inr ∘ Sum.inr ∘ w))

def readings {n m : ℕ} (x : View.Index n m → ℝ) := View.dec (WithLp.toLp 2 x)

lemma readings_cont {n m : ℕ} : Continuous (readings (n:=n) (m:=m)) :=
  View.dec_cont.comp (PiLp.continuous_toLp 2 (fun _ : View.Index n m => ℝ))

theorem law_limit (u : Ultrafilter α) (v : α → Law) [∀ i, IsProbabilityMeasure (v i)]
    (hv : CoordBound u (fun i => (v i).map encode)) :
    ∃ μ : Law, IsProbabilityMeasure μ ∧ JointAlong u v μ .D := by
  have : ∀ i, IsProbabilityMeasure ((v i).map encode) :=
    fun i => (Measure.isProbabilityMeasure_map_iff encode_meas.aemeasurable).mpr inferInstance
  obtain ⟨m,hm,h⟩ := array_limit u (fun i => (v i).map encode) hv
  refine ⟨m.map decode,(Measure.isProbabilityMeasure_map_iff decode_meas.aemeasurable).mpr hm,?_⟩
  intro n k f w _ G hg hb
  obtain ⟨C,hC⟩ := hb
  let F := fun x : ArraySpace => G (finiteView f w (decode x))
  have ht : Tendsto (fun i => ∫ x, F x ∂(v i).map encode) u (𝓝 (∫ x, F x ∂m)) :=
    array_select h (probes f w) (G ∘ readings) (hg.comp readings_cont) ⟨C,fun _ => hC _⟩
  have h₁ : Measurable (fun a => G (finiteView f w a)) := hg.measurable.comp (measurable_view f w)
  have h₂ : Measurable F := h₁.comp decode_meas
  have he (i : α) : (∫ x, F x ∂(v i).map encode) = ∫ a, G (finiteView f w a) ∂v i := by
    rw [integral_map encode_meas.aemeasurable h₂.aestronglyMeasurable]
    simp only [F,decode_encode]
  simp_rw [he] at ht
  rw [integral_map decode_meas.aemeasurable h₁.aestronglyMeasurable]
  exact ht

end Debye.Extension
