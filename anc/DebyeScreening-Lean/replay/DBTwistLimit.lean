import DBTwistCost

/-! Convergence of two independent complex activity perturbations follows
from signed mark convergence, under exponential moment control. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye
open Twisting
variable {ι : Type} {l : Filter ι} {v : ι → Law} {μ : Law} {k : ℕ}
  [∀ i, IsProbabilityMeasure (v i)] [IsProbabilityMeasure μ]

theorem MarkLimit.polynomial (h : MarkLimit l v μ)
    (hv : ∀ i, HasVertexExp (v i)) (he : HasVertexExp μ)
    {P : Sample → ℂ} (hp : MarkPoly P) :
    Tendsto (fun i => ∫ a, P a ∂v i) l (𝓝 (∫ a, P a ∂μ)) := by
  induction hp with
  | basis s w => exact h s w
  | scale z _ ih => simp_rw [integral_const_mul]; exact ih.const_mul _
  | add hp hq ih ik =>
    simp_rw [integral_add (hp.integrable he) (hq.integrable he),
      integral_add (hp.integrable (hv _)) (hq.integrable (hv _))]
    exact ih.add ik

lemma Twisting.plain {τ : Law} [IsProbabilityMeasure τ] (ht : HasVertexExp τ)
    (z : ℝ) (p m : Weight) (w : Fin k → Weight) (s : Fin k → Bool) (n : ℕ) :
    ‖(∫ a, kernel z p m w s a ∂τ) - (∫ a, approx z p m w s n a ∂τ)‖ ≤
      (1/2:ℝ)^n * ∫ a, major z p m w a ∂τ := by
  simpa only [one_mul] using rem z p m w s ht
    (measurable_const (a:=(1:ℂ))) (fun _ => norm_one) n

theorem MarkLimit.twist (h : MarkLimit l v μ)
    (hv : ∀ i, HasVertexExp (v i)) (he : HasVertexExp μ) (hu : UniformVertexExp v l)
    (z : ℝ) (p m : Weight) (w : Fin k → Weight) (s : Fin k → Bool) :
    Tendsto (fun i => ∫ a, kernel z p m w s a ∂v i) l
      (𝓝 (∫ a, kernel z p m w s a ∂μ)) := by
  obtain ⟨C,hC⟩ := Twisting.budget z p m w hu
  refine triangular_limit (A:=C)
    (f:=fun n i => ∫ a, approx z p m w s n a ∂v i)
    (x:=fun n => ∫ a, approx z p m w s n a ∂μ)
    (fun n => h.polynomial hv he (approx_poly _ _ _ _ _ _)) ?_
    (Twisting.plain he z p m w s)
  intro n
  filter_upwards [hC] with i hi
  exact (Twisting.plain (hv i) z p m w s n).trans
    (mul_le_mul_of_nonneg_left hi.2 (by positivity))

end Debye
