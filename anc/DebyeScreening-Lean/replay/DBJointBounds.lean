import DBArray

/-! # Order and integrability at weak limits
Each first or second moment used in the limit must be proved finite;
zero values of the Bochner convention are never used as bounds.
-/
open MeasureTheory Filter Topology
open scoped ENNReal Classical
noncomputable section
namespace Debye

theorem nonnegative_limit {Ω : Type} [MeasurableSpace Ω] {α : Type} {l : Filter α}
    [l.NeBot] {v : α → Measure Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, IsProbabilityMeasure (v i)]
    {F : Ω → ℝ} (hm : Measurable F) (hh : ∀ x, 0 ≤ F x)
    (h : ∀ n : ℕ, Tendsto (fun i => ∫ x, min (F x) n ∂v i) l
      (𝓝 (∫ x, min (F x) n ∂μ))) {B : ℝ}
    (hb : ∀ᶠ i in l, Integrable F (v i) ∧ (∫ x, F x ∂v i) ≤ B) :
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ B := by
  let G (n : ℕ) x := min (F x) (n:ℝ)
  have hG (n : ℕ) : Measurable (G n) := hm.min measurable_const
  have hn (n : ℕ) (x : Ω) : 0 ≤ G n x := le_min (hh x) (by positivity)
  have hi (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) : Integrable (G n) ν := by
    apply (integrable_const (n:ℝ)).mono' (hG n).aestronglyMeasurable
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hn n x)]; exact min_le_right _ _
  have hg (n : ℕ) : (∫ x, G n x ∂μ) ≤ B := by
    apply le_of_tendsto (h n)
    filter_upwards [hb] with i h'
    exact (integral_mono (hi (v i) n) h'.1 (fun x => min_le_left _ _)).trans h'.2
  have hB : 0 ≤ B := (integral_nonneg (hn 0)).trans (hg 0)
  let g (n : ℕ) x := ENNReal.ofReal (G n x)
  have hsup : (fun x => ENNReal.ofReal (F x)) = (fun x => ⨆ n, g n x) := by
    funext x
    apply le_antisymm
    · obtain ⟨n,hn⟩ := exists_nat_gt (F x)
      exact le_iSup_of_le n (by simp only [g,G,min_eq_left hn.le,le_refl])
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hg' : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal B := by
    rw [hsup,lintegral_iSup (f:=g) (fun n => (hG n).ennreal_ofReal)
      (fun i j hij x => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij)))]
    apply iSup_le
    intro n
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal (hi μ n) (ae_of_all _ (hn n))]
    exact ENNReal.ofReal_le_ofReal (hg n)
  have hf : Integrable F μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hh)).mpr
      (lt_of_le_of_lt hg' ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hh)] at hg'
  exact ⟨hf,(ENNReal.ofReal_le_ofReal_iff hB).mp hg'⟩

variable {α : Type} {l : Filter α} {v : α → Law} {μ : Law} {b : Wall}
variable [∀ i, IsProbabilityMeasure (v i)] [IsProbabilityMeasure μ]

theorem JointAlong.hasExp [l.NeBot] (h : JointAlong l v μ b)
    (hu : UniformVertexExp v l) : HasVertexExp μ := by
  intro w t ht
  obtain ⟨C,hC⟩ := hu w t ht
  refine (nonnegative_limit (F:=fun a : Sample => Real.exp (t * ‖a.2 w‖))
    (by fun_prop) (fun _ => (Real.exp_pos _).le) (fun n => ?_) hC).1
  refine h 0 1 Fin.elim0 (fun _ => w) (Or.inr fun i => i.elim0)
    (fun x => min (Real.exp (t * ‖x.2 0‖)) n) (by fun_prop) ⟨n,fun x => ?_⟩
  rw [abs_of_nonneg (le_min (Real.exp_pos _).le (Nat.cast_nonneg _))]
  exact min_le_right _ _

theorem JointAlong.complex (h : JointAlong l v μ b)
    {n k : ℕ} (f : Fin n → Test) (w : Fin k → Weight)
    (hf : b = .D ∨ ∀ i, neutral (f i))
    (G : View.Raw n k → ℂ) (hg : Continuous G) (hb : ∃ C, ∀ x, ‖G x‖ ≤ C) :
    Tendsto (fun i => ∫ x, G (finiteView f w x) ∂v i) l (𝓝 (∫ x, G (finiteView f w x) ∂μ)) := by
  obtain ⟨C,hC⟩ := hb
  have hr := h n k f w hf (fun x => (G x).re) (by fun_prop)
    ⟨C,fun x => (Complex.abs_re_le_norm _).trans (hC x)⟩
  have hi := h n k f w hf (fun x => (G x).im) (by fun_prop)
    ⟨C,fun x => (Complex.abs_im_le_norm _).trans (hC x)⟩
  have hx (ν : Law) [IsProbabilityMeasure ν] :
      Integrable (fun x => G (finiteView f w x)) ν :=
    (integrable_const C).mono' (hg.measurable.comp (measurable_view f w)).aestronglyMeasurable
      (ae_of_all _ fun _ => hC _)
  have he (ν : Law) [IsProbabilityMeasure ν] :
      (∫ x, G (finiteView f w x) ∂ν) =
      ((∫ x, (G (finiteView f w x)).re ∂ν : ℝ) : ℂ) +
      ((∫ x, (G (finiteView f w x)).im ∂ν : ℝ) : ℂ) * Complex.I := by
    exact Complex.ext (by simpa using (integral_re (hx ν)).symm)
      (by simpa using (integral_im (hx ν)).symm)
  simp_rw [he]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul tendsto_const_nhds)

end Debye
