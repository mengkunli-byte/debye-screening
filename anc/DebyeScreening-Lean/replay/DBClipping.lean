import DBJointBounds

/-! Uniform approximation on an unbounded Fourier family, with an
explicit integrated error controlled by a second moment. -/

open MeasureTheory Filter Topology
noncomputable section
namespace Debye

def soft (n : ℕ) (z : ℂ) : ℂ := ((1+(1/2:ℝ)^n * ‖z‖)⁻¹) • z

lemma soft_cont (n : ℕ) : Continuous (soft n) := by
  unfold soft
  have h : Continuous (fun z : ℂ => 1+(1/2:ℝ)^n * ‖z‖) := by fun_prop
  exact (h.inv₀ (fun z => by dsimp; positivity)).smul continuous_id

lemma soft_bound (n : ℕ) (z : ℂ) : ‖soft n z‖ ≤ ((1/2:ℝ)^n)⁻¹ := by
  rw [soft,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith

lemma soft_error (n : ℕ) (z : ℂ) : ‖z - soft n z‖ ≤ (1/2:ℝ)^n * ‖z‖^2 := by
  let τ := (1/2:ℝ)^n * ‖z‖
  have hp : 0 ≤ τ := by unfold τ; positivity
  have h : ‖(1:ℝ) - (1+τ)⁻¹‖ ≤ τ := by
    rw [Real.norm_eq_abs,show 1 - (1+τ)⁻¹ = τ/(1+τ) by field_simp; ring,
      abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    nlinarith
  calc
    _ = ‖((1:ℝ) - (1+τ)⁻¹) • z‖ := by rw [sub_smul,one_smul]; rfl
    _ ≤ τ * ‖z‖ := by rw [norm_smul]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := by unfold τ; ring

lemma integrated_soft {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ) {f : Ω → ℂ} (hi : Integrable f μ) {g : Ω → ℝ}
    (hg : Integrable g μ) (hb : ∀ x, ‖f x‖^2 ≤ g x) :
    ‖(∫ x, f x ∂μ) - (∫ x, soft n (f x) ∂μ)‖ ≤ (1/2:ℝ)^n * ∫ x, g x ∂μ := by
  have h' : Integrable (fun x => soft n (f x)) μ :=
    (integrable_const _).mono' ((soft_cont n).comp_aestronglyMeasurable hi.1)
      (ae_of_all _ fun x => soft_bound n (f x))
  rw [← integral_sub hi h',← integral_const_mul]
  apply norm_integral_le_of_norm_le (hg.const_mul _)
  exact ae_of_all _ fun x => (soft_error n _).trans (mul_le_mul_of_nonneg_left (hb x) (by positivity))

variable {α : Type} {l : Filter α} {v : α → Law} {μ : Law} {b : Wall}
variable [∀ i, IsProbabilityMeasure (v i)] [IsProbabilityMeasure μ]

theorem JointAlong.square_integrable [l.NeBot] (h : JointAlong l v μ b)
    {n k : ℕ} (f : Fin n → Test) (w : Fin k → Weight)
    (hf : b = .D ∨ ∀ i, neutral (f i))
    (G : View.Raw n k → ℂ) (hg : Continuous G)
    (hB : ExpMark.Budget v l (fun x => ‖G (finiteView f w x)‖^2)) :
    Integrable (fun x => ‖G (finiteView f w x)‖^2) μ ∧
    Tendsto (fun i => ∫ x, G (finiteView f w x) ∂v i) l (𝓝 (∫ x, G (finiteView f w x) ∂μ)) := by
  obtain ⟨C,hC⟩ := hB
  let F := G ∘ finiteView f w
  have hm : Measurable F := hg.measurable.comp (measurable_view f w)
  have hsd : Integrable (fun x => ‖F x‖^2) μ ∧ (∫ x, ‖F x‖^2 ∂μ) ≤ C := by
    refine nonnegative_limit (hm.norm.pow_const 2) (fun x => sq_nonneg _) (fun i => ?_) hC
    refine h n k f w hf (fun y => min (‖G y‖^2) i) (by fun_prop) ⟨i,fun x => ?_⟩
    rw [abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_right _ _
  have hi (ν : Law) [IsProbabilityMeasure ν] (h : Integrable (fun x => ‖F x‖^2) ν) :
      Integrable F ν := by
    apply (h.add (integrable_const (1:ℝ))).mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun x => by dsimp; nlinarith
  refine ⟨hsd.1,triangular_limit (A:=C) (B:=C)
    (f:=fun t i => ∫ x, soft t (F x) ∂v i) (x:=fun t => ∫ x, soft t (F x) ∂μ)
    (fun t => h.complex f w hf (soft t ∘ G) ((soft_cont t).comp hg) ⟨_,fun y => soft_bound t _⟩) ?_ ?_⟩
  · intro t
    filter_upwards [hC] with i h'
    exact (integrated_soft t (hi _ h'.1) h'.1 (fun _ => le_rfl)).trans
      (mul_le_mul_of_nonneg_left h'.2 (by positivity))
  · exact fun t => (integrated_soft t (hi _ hsd.1) hsd.1 (fun _ => le_rfl)).trans
      (mul_le_mul_of_nonneg_left hsd.2 (by positivity))

end Debye
