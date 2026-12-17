import DBRatioHistory
import DBRatioPythagoras

/-! Comparing positive linear statistics by sitewise covariance,
even when their input field is signed. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {B : RealBox ι}

abbrev LinearReading (ι : Type) := (ι → ℝ) →ₗ[ℝ] ℝ

namespace LinearReading

def volt (f : LinearReading ι) (i : ι) := f ((Pi.basisFun ℝ ι) i)

lemma repr (f : LinearReading ι) : f = (fieldSum (volt f) : (ι → ℝ) → ℝ) := by
  ext x
  have h := congrArg f ((Pi.basisFun ℝ ι).sum_repr x)
  simpa [fieldSum,volt,mul_comm] using h.symm

lemma sq (h : B.Grounded) (f : LinearReading ι) :
    Integrable (fun x => (f x)^2) B.law := by
  rw [repr f]
  exact (fieldSum_mem _ (B.coord_L2 h)).integrable_sq

lemma compare (h : B.Grounded) {f g : LinearReading ι}
    (hf : ∀ x,0 ≤ x → 0 ≤ f x) (hg : ∀ x,0 ≤ x → f x ≤ g x) :
    (∫ x,(f x)^2 ∂B.law) ≤ ∫ x,(g x)^2 ∂B.law := by
  have := B.prob h
  have hp i : 0 ≤ (Pi.basisFun ℝ ι) i := by
    intro j
    simp [Pi.basisFun_apply,Pi.single_apply]
    split <;> norm_num
  rw [repr f,repr g,signed_variance h,signed_variance h]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hg _ (hp i)) (hg _ (hp j))
    (hf _ (hp j)) ((hf _ (hp i)).trans (hg _ (hp i))))
      ((B.assoc h).fieldCov_nonneg (B.coord_L2 h) _ _)

lemma variance (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (f : LinearReading ι) {V : ℝ} (hd : ∀ x,2*f x-B.q x ≤ V) :
    (∫ x,(f x)^2 ∂B.law) ≤ V := by
  rw [repr f] at hd ⊢
  exact real_variance h ha _ hd

lemma diff (h : B.Grounded) (f g : LinearReading ι) :
    (∫ x,((f-g) x)^2 ∂B.law) ≤
    2*((∫ x,(f x)^2 ∂B.law) + (∫ x,(g x)^2 ∂B.law)) := by
  rw [←integral_add (sq h f) (sq h g),←integral_const_mul]
  apply integral_mono (sq h _) (((sq h f).add (sq h g)).const_mul _)
  intro x
  simp only [LinearMap.sub_apply,Pi.add_apply]
  linarith only [sq_nonneg (f x + g x)]

end LinearReading
end Debye.Pins
