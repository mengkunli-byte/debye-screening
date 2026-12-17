import DBIsoMeas
import DBGridFree
import DBGridMix

/-! One white-noise space and one independent angle. The angle is
unused at a grounded wall. A sample may be modified separately for
each probe, but never within a finite characteristic function. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Iso
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure (E → ℝ)} [IsProbabilityMeasure μ]

def angular (b : Wall) (q : Square) (p : Probe) :=
  if b = .D then (0:ℝ) else p.read q 1

def reading (b : Wall) (q : Square) (v : Probe → E) (F : (E → ℝ) × E → ℝ)
    (r : (E → ℝ) × ℝ) (p : Probe) :=
  F (r.1, v p) + r.2 * angular b q p

lemma reading_char (hw : White μ) (b : Wall) (q : Square) (v : Probe → E)
    {F : (E → ℝ) × E → ℝ} (hF : ∀ x : E, ∀ᵐ z ∂μ, F (z,x) = z x)
    {n : ℕ} (p : Fin n → Probe) (a : Fin n → ℝ) :
    (∫ r, phase (∑ i,a i*reading b q v F r (p i)) ∂μ.prod Grid.angleLaw) =
      (Real.exp (-(‖∑ i,a i • v (p i)‖^2)/2) : ℂ) * angleFactor b q p a := by
  have h (r : (E → ℝ) × ℝ) : phase (∑ i,a i*reading b q v F r (p i)) =
      phase (∑ i,a i * F (r.1,v (p i))) *
        phase (r.2 * (∑ i, a i * angular b q (p i))) := by
    rw [← Grid.phase_add,Finset.mul_sum,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold reading
    ring
  have ha : Grid.angleChar (∑ i, a i * angular b q (p i)) = angleFactor b q p a := by
    by_cases h : b = .D
    · simp [h,angular,angleFactor]
    · simp only [angular,h,ite_false,angleFactor,Grid.angleChar]
  simp_rw [h]
  rw [integral_prod_mul (μ:=μ) (ν:=Grid.angleLaw) (fun x => phase (∑ i,a i * F (x,v (p i))))
      (fun t => phase (t * ∑ i,a i * angular b q (p i))), Grid.integral_angle,ha]
  congr 1
  refine Eq.trans ?_ (hw (Fin n) (fun i => v (p i)) a)
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr (fun i => hF (v (p i)))] with z hz
  exact congrArg phase (Finset.sum_congr rfl fun i _ => congrArg (a i * ·) (hz i))

end Debye.Iso
