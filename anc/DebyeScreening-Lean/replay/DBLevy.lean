import DBFourier
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Mixed moments imply *joint* weak convergence through the
finite-dimensional Lévy theorem; no marginal-only shortcut. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye

def JointAlong {α : Type} (l : Filter α) (v : α → Law) (μ : Law) (b : Wall) : Prop :=
  ∀ (n m : ℕ) (f : Fin n → Test) (w : Fin m → Weight),
    (b = .D ∨ ∀ i, neutral (f i)) →
    ∀ (G : ((Fin n → ℝ) × (Fin m → ℂ)) → ℝ),
      Continuous G → (∃ M, ∀ x, |G x| ≤ M) →
      Tendsto (fun i => ∫ a, G (finiteView f w a) ∂v i) l
        (𝓝 (∫ a, G (finiteView f w a) ∂μ))

namespace View
variable {n m : ℕ}

abbrev Index (n m : ℕ) := Fin n ⊕ Fin m ⊕ Fin m
abbrev Space (n m : ℕ) := EuclideanSpace ℝ (Index n m)
abbrev Raw (n m : ℕ) := (Fin n → ℝ) × (Fin m → ℂ)

def enc (p : Raw n m) : Space n m :=
  WithLp.toLp 2 (Sum.elim p.1 (Sum.elim (fun i => (p.2 i).re) (fun i => (p.2 i).im)))

def dec (x : Space n m) : Raw n m :=
  (fun i => x (.inl i), fun i => (x (.inr (.inl i)) : ℂ) + x (.inr (.inr i)) * Complex.I)

theorem enc_cont : Continuous (enc (n:=n) (m:=m)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Index n m => ℝ)).comp (continuous_pi ?_)
  intro i
  rcases i with i|i|i
  · exact (continuous_apply i).comp continuous_fst
  · exact Complex.continuous_re.comp ((continuous_apply i).comp continuous_snd)
  · exact Complex.continuous_im.comp ((continuous_apply i).comp continuous_snd)

theorem dec_cont : Continuous (dec (n:=n) (m:=m)) := by
  unfold dec
  fun_prop

@[simp] lemma dec_enc (p : Raw n m) : dec (enc p) = p := by
  apply Prod.ext
  · rfl
  · exact funext fun i => Complex.re_add_im (p.2 i)

def projection (f : Fin n → Test) (w : Fin m → Weight) := enc ∘ finiteView f w

lemma projection_meas (f : Fin n → Test) (w : Fin m → Weight) :
    Measurable (projection f w) := enc_cont.measurable.comp (measurable_view f w)

def projected (μ : Law) [IsProbabilityMeasure μ] (f : Fin n → Test) (w : Fin m → Weight) :
    ProbabilityMeasure (Space n m) :=
  ⟨μ.map (projection f w), (Measure.isProbabilityMeasure_map_iff
    (projection_meas f w).aemeasurable).mpr inferInstance⟩

lemma projected_fourier (μ : Law) [IsProbabilityMeasure μ] (f : Fin n → Test)
    (w : Fin m → Weight) (t : Space n m) :
    charFun (projected μ f w) t = ∫ a, fullAngle (fun i => t (.inl i)) f
      (fun i => t (.inr (.inl i))) (fun i => t (.inr (.inr i))) w a ∂μ := by
  change charFun (μ.map (projection f w)) t = _
  rw [charFun_apply, integral_map (projection_meas f w).aemeasurable
    (show AEStronglyMeasurable (fun x => Complex.exp (↑(inner ℝ x t) * Complex.I))
      (μ.map (projection f w)) from Continuous.aestronglyMeasurable (by fun_prop))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro a
  have h : inner ℝ (projection f w a) t =
      ∑ i, t (.inl i) * RealField (f i) a +
      markAngle (fun i => t (.inr (.inl i))) (fun i => t (.inr (.inr i))) w a := by
    rw [PiLp.inner_apply,Fintype.sum_sum_type,Fintype.sum_sum_type,markAngle,Finset.sum_add_distrib]
    simp only [RCLike.inner_apply,conj_trivial]
    rfl
  dsimp only
  rw [h,mul_comm,fullAngle,realAngle,← Grid.phase_add]
  rfl

lemma projected_integral (μ : Law) [IsProbabilityMeasure μ] (f : Fin n → Test)
    (w : Fin m → Weight) (G : Raw n m → ℝ) (hG : Continuous G) :
    (∫ x, G (dec x) ∂(projected μ f w : Measure (Space n m))) =
      ∫ a, G (finiteView f w a) ∂μ := by
  rw [projected]
  change (∫ x, G (dec x) ∂μ.map (projection f w)) = _
  erw [integral_map (projection_meas f w).aemeasurable
    (hG.comp dec_cont).aestronglyMeasurable]
  simp [projection]

end View

variable {α : Type} {l : Filter α} {v : α → Law} {μ : Law} {b : Wall}

/-- The countability condition is on the limit filter, not on the tests.
It applies both to natural mesh rates and to the full exhaustion filter. -/
theorem MixedLimit.joint [l.IsCountablyGenerated]
    [∀ i, IsProbabilityMeasure (v i)] [IsProbabilityMeasure μ]
    (h : MixedLimit l v μ b) (hv : ∀ i, HasVertexExp (v i)) (he : HasVertexExp μ)
    (hu : UniformVertexExp v l) : JointAlong l v μ b := by
  intro n m f w hf G hG hb
  obtain ⟨C,hC⟩ := hb
  let g : BoundedContinuousFunction (View.Space n m) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨G ∘ View.dec, hG.comp View.dec_cont⟩ (C+C)
      (by intro x y; rw [Real.dist_eq]; exact (abs_sub _ _).trans (add_le_add (hC _) (hC _)))
  have ht : Tendsto (fun i => View.projected (v i) f w) l (𝓝 (View.projected μ f w)) := by
    rw [tendsto_iff_seq_tendsto]
    intro x hx
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    simp only [Function.comp_apply,View.projected_fourier]
    exact (h.fourier hv he hu _ f hf _ _ w).comp hx
  have H := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht g
  change Tendsto (fun i => ∫ x, G (View.dec x) ∂(View.projected (v i) f w :
    Measure (View.Space n m))) l (𝓝 (∫ x, G (View.dec x) ∂(View.projected μ f w :
    Measure (View.Space n m)))) at H
  simpa only [View.projected_integral _ _ _ _ hG] using H

instance : Square.exhaust.IsCountablyGenerated := by unfold Square.exhaust; infer_instance

theorem MixedLimit.bulk {v : Square → Law} [∀ i, IsProbabilityMeasure (v i)] [IsProbabilityMeasure μ]
    (h : MixedLimit Square.exhaust v μ b) (hv : ∀ i, HasVertexExp (v i)) (he : HasVertexExp μ)
    (hu : UniformVertexExp v Square.exhaust) : Joint b v μ :=
  h.joint hv he hu

end Debye
