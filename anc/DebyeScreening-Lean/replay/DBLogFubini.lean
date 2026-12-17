import DBLogEdge
import DBCircleStep

/-! Fubini across two independently chosen circle cutoffs. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Radial
open Grid Contour
variable {x y : Plane} {a b d p : ℝ} {Q : Square} {w : Wall}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}

abbrev rect (Q : Square) (a b : ℝ) :=
  (volume.restrict (Q.core a)).prod (volume.restrict (Q.core b))

lemma rect_finite (Q : Square) (a b : ℝ) : IsFiniteMeasure (rect Q a b) := by
  have := Q.core_finite a
  have := Q.core_finite b
  unfold rect
  infer_instance

lemma rect_inside (Q : Square) (a b : ℝ) :
    ∀ᵐ z ∂rect Q a b, z.1 ∈ Q.core a ∧ z.2 ∈ Q.core b := by
  unfold rect
  rw [Measure.prod_restrict]
  exact ae_restrict_mem ((core_meas Q a).prod (core_meas Q b))

def output (Q : Square) (X : Ω → Probe → ℝ) (f : Plane → ℂ) (t a α : ℝ) (ω : Ω) : ℂ :=
  α • ∫ x in Q.core a, f x * phase (t * X ω (.circle x a))

def times (f : Plane → ℂ) (z : Plane × Plane) := f z.1 * star (f z.2)

lemma phase_pair (s t u : ℝ) :
    phase (s*t) * star (phase (s*u)) = phase (s*(t-u)) := by
  rw [show star (phase (s*u)) = signed (phase (s*u)) false by simp [signed],
    signed_phase, ← phase_add]
  simp [charge,sub_eq_add_neg,mul_add]

omit [MeasurableSpace Ω] in
lemma prod_eq (Q : Square) (X : Ω → Probe → ℝ) (f : Plane → ℂ) (t a b α γ : ℝ) (ω : Ω) :
    output Q X f t a α ω * star (output Q X f t b γ ω) =
      (α*γ) • ∫ z, times f z * phase (t*(X ω (.circle z.1 a) - X ω (.circle z.2 b)))
        ∂rect Q a b := by
  have := Q.core_finite a
  have := Q.core_finite b
  have he (z : Plane × Plane) : times f z *
      phase (t*(X ω (.circle z.1 a) - X ω (.circle z.2 b))) =
      (f z.1 * phase (t * X ω (.circle z.1 a))) *
      star (f z.2 * phase (t * X ω (.circle z.2 b))) := by
    rw [← phase_pair,times,star_mul]
    ring
  simp_rw [he]
  rw [rect,integral_prod_mul (fun x => f x * phase (t * X ω (.circle x a)))
    (fun x => star (f x * phase (t * X ω (.circle x b))))]
  have ht (g : Plane → ℂ) :
      (∫ x in Q.core b, star (g x)) = star (∫ x in Q.core b, g x) :=
    integral_conj (𝕜:=ℂ)
  rw [ht (fun x => f x * phase (t * X ω (.circle x b))),output,output]
  simp only [Complex.real_smul,star_mul,Complex.ofReal_mul,show star (γ:ℂ)=(γ:ℂ) by simp]
  ring

lemma pair_fubini (hg : GaussianBox w Q d μ X) (ha : 0 < a) (hb : 0 < b)
    {f : Plane → ℂ} {L : ℝ} (hf : Measurable f) (hL : ∀ x, ‖f x‖ ≤ L) (t α γ : ℝ) :
    Integrable (fun ω => output Q X f t a α ω * star (output Q X f t b γ ω)) μ ∧
    (∫ ω, output Q X f t a α ω * star (output Q X f t b γ ω) ∂μ) =
      ∫ z, times f z * ((α*γ) • corr μ X t a b z.1 z.2) ∂rect Q a b := by
  have := hg.1
  have := rect_finite Q a b
  let F := fun (ω : Ω) (z : Plane × Plane) => times f z *
    phase (t * (X ω (.circle z.1 a) - X ω (.circle z.2 b)))
  have hm : Measurable (Function.uncurry F) :=
    ((hf.comp measurable_snd.fst).mul (continuous_star.measurable.comp (hf.comp measurable_snd.snd))).mul
      ((show Continuous phase by unfold phase; fun_prop).measurable.comp
        (measurable_const.mul (((hg.2.2.1 _ ha).comp
          (measurable_fst.prodMk measurable_snd.fst)).sub
            ((hg.2.2.1 _ hb).comp (measurable_fst.prodMk measurable_snd.snd)))))
  have hi : Integrable (Function.uncurry F) (μ.prod (rect Q a b)) := by
    refine (integrable_const (L*L)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry,F,times,norm_mul,phase_norm,norm_star,mul_one]
    exact mul_le_mul (hL _) (hL _) (norm_nonneg _) ((norm_nonneg _).trans (hL (0:Plane)))
  simp_rw [prod_eq]
  refine ⟨hi.integral_prod_left.smul (α*γ),?_⟩
  rw [integral_smul,integral_integral_swap hi]
  simp only [F,corr,integral_const_mul,mul_smul_comm,integral_smul]

end Debye.Radial
