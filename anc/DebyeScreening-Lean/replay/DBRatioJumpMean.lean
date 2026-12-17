import DBRatioSlitFee
import DBSubVariance
/-! Two applications of the same cutoff: conditional Gaussian price
averaged against the interacting measure, and sensitivity at one vertex. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

def slopeEnergy (B : RealBox ι) (η : ι → ℝ) :=
  B.K * ∑ e ∈ B.bonds,(η e.1-η e.2)^2

omit [DecidableEq ι] [Fintype ι] in
lemma slopeEnergy_nn (h : Admits B I) (η : ι → ℝ) : 0 ≤ slopeEnergy B η :=
  mul_nonneg h.1.le (sum_nonneg fun _ _ => sq_nonneg _)

lemma ext_sq_int (h : B.Grounded) (I : Finset ι) (p : ι) :
    Integrable (fun x => (extension B I x p)^2) B.law := by
  obtain ⟨L,hL⟩ := ext_linear (admits_all h I)
  simpa only [LinearMap.comp_apply,LinearMap.proj_apply,hL] using
    LinearReading.sq h ((LinearMap.proj p).comp L)

lemma jump_dom (h : Admits B I) (x η : ι → ℝ)
    (hi : ∀ i∉I,η i=0) (hx : ∀ i∈X,η i=1) :
    B.q (jump B I X x) ≤ B.K *
      (∑ e ∈ B.bonds,(η e.1 - η e.2)^2 *
        ((extension B I x e.1)^2 + (extension B I x e.2)^2)) := by
  apply (jump_cutoff h x η hi hx).trans
  apply mul_le_mul_of_nonneg_left _ h.1.le
  apply sum_le_sum
  intro e _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith only [sq_nonneg (extension B I x e.1-extension B I x e.2),
    sq_nonneg (extension B I x e.1),sq_nonneg (extension B I x e.2)]

theorem jump_mean (h : B.Grounded) (η : ι → ℝ)
    (hi : ∀ i∉I,η i=0) (hx : ∀ i∈X,η i=1)
    {V E : ℝ}
    (hv : ∀ e∈B.bonds,η e.1 ≠ η e.2 →
      (∫ x,(extension B I x e.1)^2 ∂B.law) ≤ V ∧
      (∫ x,(extension B I x e.2)^2 ∂B.law) ≤ V)
    (hc : slopeEnergy B η * (V+V) ≤ E) :
    AvgEnergy B I X E := by
  let F := fun (e : ι × ι) (x : ι → ℝ) =>
    (η e.1 - η e.2)^2 * ((extension B I x e.1)^2 + (extension B I x e.2)^2)
  have hf (e) (_ : e∈B.bonds) : Integrable (F e) B.law :=
    ((ext_sq_int h I e.1).add (ext_sq_int h I e.2)).const_mul _
  refine ⟨fun x => B.K * (∑ e ∈ B.bonds,F e x),
    (integrable_finsetSum _ hf).const_mul _,fun x => jump_dom (admits_all h I) x η hi hx,?_⟩
  apply le_trans _ hc
  rw [slopeEnergy,mul_assoc,sum_mul,integral_const_mul,integral_finsetSum _ hf]
  apply mul_le_mul_of_nonneg_left _ h.1.le
  apply sum_le_sum
  intro e he
  unfold F
  rw [integral_const_mul,integral_add (ext_sq_int h _ _) (ext_sq_int h _ _)]
  by_cases hu : η e.1 = η e.2
  · simp [hu]
  exact mul_le_mul_of_nonneg_left (add_le_add (hv e he hu).1 (hv e he hu).2) (sq_nonneg _)

theorem jump_spot (h : Admits B I) (η : ι → ℝ)
    (hi : ∀ i∉I,η i=0) (hx : ∀ i∈X,η i=1)
    (p : ι) {V E : ℝ}
    (hv : ∀ e∈B.bonds,η e.1 ≠ η e.2 →
      |extension B I (Pi.single p 1) e.1| ≤ V ∧ |extension B I (Pi.single p 1) e.2| ≤ V)
    (hc : slopeEnergy B η * V^2 ≤ E) :
    B.q (jump B I X (Pi.single p 1)) ≤ E := by
  apply (jump_cutoff h _ η hi hx).trans
  apply le_trans _ hc
  rw [slopeEnergy,mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ h.1.le
  apply sum_le_sum
  intro e he
  by_cases hu : η e.1 = η e.2
  · simp [hu]
  rw [mul_assoc,sq V]
  obtain ⟨h₁,h₂⟩ := hv e he hu
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁))

end Debye.Pins
