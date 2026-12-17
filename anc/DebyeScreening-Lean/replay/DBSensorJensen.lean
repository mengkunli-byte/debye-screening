import DBSensorPower
/-! Retain like charges with replacement. No pointwise bounds for the
off-diagonal entries of the singular covariance are needed. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Sensor
variable {ι : Type} [Fintype ι]

def avg (w : ι → ℝ) : Observable ι := ∑ i, w i • LinearMap.proj i
def point (i : ι) : Observable ι := LinearMap.proj i
def diag (A : Order.CovOp ι) (w : ι → ℝ) :=
  ∑ i, w i * point i (A (point i))
def cost (A : Order.CovOp ι) (w : ι → ℝ) (f : Observable ι) (n : ℕ) :=
   f (A f) - (n:ℝ) * (f (A (avg w)) + avg w (A f)) +
   n * diag A w + (n:ℝ) * (n-1:ℝ) * avg w (A (avg w))

lemma average_right (w : ι → ℝ) (A : Order.CovOp ι) (f : Observable ι) :
   (∑ i, w i * f (A (point i))) = f (A (avg w)) := by
  simp [avg,point]

lemma average_left (w : ι → ℝ) (A : Order.CovOp ι) (f : Observable ι) :
   (∑ i, w i * point i (A f)) = avg w (A f) := by
  simp [avg,point]

lemma cost_update (w : ι → ℝ) (hw : ∑ i, w i = 1) (A : Order.CovOp ι)
    (f : Observable ι) (n : ℕ) :
    (∑ i, w i * cost A w (f-point i) n) = cost A w f (n+1) := by
  have he (i : ι) : w i * cost A w (f-point i) n =
      w i * cost A w f n - w i * f (A (point i)) - w i * point i (A f) +
      w i * point i (A (point i)) +
      (n:ℝ) * (w i * point i (A (avg w)) + w i * avg w (A (point i))) := by
    simp only [cost,map_sub,LinearMap.sub_apply]; ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,
     average_right,average_left,show (∑ i, w i * point i (A (point i))) = diag A w from rfl]
  rw [← sum_mul,hw]
  unfold cost
  push_cast
  ring

lemma jensen (w t : ι → ℝ) (hw : ∑ i, w i = 1) (hp : 0 ≤ w) :
    Real.exp (∑ i, w i * t i) ≤ ∑ i, w i * Real.exp (t i) := by
  let m := ∑ i, w i * t i
  have h : (∑ i, w i * (t i-m+1)) = 1 := by
    simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,←sum_mul,hw,
      one_mul,m,sub_self,zero_add]
  calc
    _ = ∑ i, w i * (t i - m + 1) * Real.exp m := by rw [←sum_mul,h,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hp i)
      exact le_trans (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
        (Real.exp_pos _).le) (by rw [←Real.exp_add,sub_add_cancel])

theorem like {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ] {A : Order.CovOp ι}
    (h : Order.Centred μ A) (w : ι → ℝ) (hw : ∑ i, w i = 1) (hp : 0 ≤ w)
    (M : ℝ) (hM : 0 ≤ M) (f : Observable ι) (n : ℕ) :
    (M/2)^n * Real.exp (-cost A w f n/2) ≤ coeff μ (M • w) f n n := by
  induction n generalizing f with
  | zero =>
    rw [start μ h]; simp [cost]
  | succ n ih =>
    let t (i : ι) := -cost A w (f-point i) n / 2
    have hu : (∑ i, w i * t i) = -cost A w f (n+1) / 2 := by
      simp only [t,←mul_div_assoc,mul_neg,←sum_div,sum_neg_distrib,cost_update w hw]
    rw [next,←hu]
    apply le_trans (mul_le_mul_of_nonneg_left (jensen w t hw hp) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Nat.cast_succ,add_sub_cancel_right]
    have ht : M • w ≥ 0 := fun i => mul_nonneg hM (hp i)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (positive h ht _ _ _)) (div_nonneg (ht i) zero_le_two))
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (f-point i)) (div_nonneg (ht i) zero_le_two))
    rw [pow_succ,Pi.smul_apply,smul_eq_mul]
    exact le_of_eq (by unfold t; ring)

theorem target_terms {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    {A : Order.CovOp ι} (h : Order.Centred μ A)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) (hp : 0 ≤ w)
    (M : ℝ) (hM : 0 ≤ M) (n : ℕ) :
    (M/2)^n * Real.exp (-((n:ℝ) * diag A w +
      (n:ℝ)*((n:ℝ)-1) * avg w (A (avg w)))/2) ≤ coeff μ (M • w) 0 n n := by
  simpa only [cost,map_zero,LinearMap.zero_apply,zero_add,mul_zero,sub_zero]
    using like h w hw hp M hM 0 n

end Debye.Sensor

