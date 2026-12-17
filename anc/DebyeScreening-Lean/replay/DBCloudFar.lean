import DBCloudNear
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ComplexConjugate Classical
noncomputable section
namespace Debye.Recovery.Cloud
variable {m M J k h T : ℕ} {U V : Plane} {α e : ℝ}
  {X : Type} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [BorelSpace X] {μ : Measure X} [IsGaussian μ] {F : Plane → StrongDual ℝ X}

/-! Apartness controls the covariance, uniformly in all local sites. -/
lemma away (hT : 5≤T) (hk : 0<k) (h : (T:ℝ)*k ≤ ‖U-V‖) (a b : Square k) :
    ((T:ℝ)-4)*k ≤ ‖place k U a-place k V b‖ ∧
    (1:ℝ) ≤ ‖place k U a-place k V b‖ := by
  have h₀ := norm_add_le (place k U a-place k V b) (grid 1 k b-grid 1 k a)
  rw [show place k U a-place k V b+(grid 1 k b-grid 1 k a) = U-V by
    unfold place;abel] at h₀
  have g : ((T:ℝ)-4)*k ≤ ‖place k U a-place k V b‖ := by
    linarith [norm_sub_le (grid 1 k b) (grid 1 k a),grid_norm a,grid_norm b]
  refine ⟨g, le_trans ?_ g⟩
  exact one_le_mul_of_one_le_of_one_le (by linarith [show (5:ℝ)≤T by exact_mod_cast hT])
    (Nat.one_le_cast.mpr hk)

lemma far_kernel (hT : 5≤T) (hk : 0<k) (h : (T:ℝ)*k ≤ ‖U-V‖) (a b : Square k) :
    logKernel α e 1 (place k U a) (place k V b) =
      -(α*Real.log ‖place k U a-place k V b‖) := by
  have hg := (away hT hk h a b).2
  have hd : place k U a ≠ place k V b := sub_ne_zero.mp
    (norm_pos_iff.mp (zero_lt_one.trans_le hg))
  rw [logKernel,ite_eq_right hd,add_zero,distH,max_eq_left hg]

lemma far_segment (ha : 0≤α) (hT : 5≤T) (hk : 0<k)
    (h : (T:ℝ)*k ≤ ‖U-V‖) (a b d : Square k) :
    logKernel α e 1 (place k U a) (place k V b) -
      logKernel α e 1 (place k U a) (place k V d) ≤ α * (4 / ((T:ℝ) - 4)) := by
  have hT' : 0 < (T:ℝ)-4 := by linarith [show (5:ℝ)≤T by exact_mod_cast hT]
  have hr := (away hT hk h a b).1
  have hp := zero_lt_one.trans_le (away hT hk h a b).2
  have hq := zero_lt_one.trans_le (away hT hk h a d).2
  have h₀ := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h₀
  have h₁ := norm_sub_le (place k U a-place k V b) (place k V d-place k V b)
  rw [sub_sub_sub_cancel_right] at h₁
  have h₂ := same_bound (U:=V) d b
  have h₃ : ‖place k U a-place k V d‖ / ‖place k U a-place k V b‖ - 1 ≤
      4/((T:ℝ)-4) := by
    rw [show ‖place k U a-place k V d‖ / ‖place k U a-place k V b‖ - 1 =
        (‖place k U a-place k V d‖ - ‖place k U a-place k V b‖) / ‖place k U a-place k V b‖ by rw [sub_div,div_self hp.ne'],div_le_div_iff₀ hp hT']
    linarith [mul_le_mul_of_nonneg_right (show ‖place k U a-place k V d‖ -
      ‖place k U a-place k V b‖ ≤ 4*(k:ℝ) by linarith) hT'.le]
  rw [far_kernel hT hk h,far_kernel hT hk h]
  linarith [mul_le_mul_of_nonneg_left (h₀.trans h₃) ha]

lemma far_sum (ha : 0≤α) (hT : 5≤T) (hk : 0<k)
    (h : (T:ℝ)*k ≤ ‖U-V‖) :
    av k (fun a => av k (fun b => Real.exp (bracket α e k U V a b))) ≤
      Real.exp (8*α/((T:ℝ)-4)) := by
  apply av_bound hk
  intro a
  apply av_bound hk
  intro b
  rw [Real.exp_le_exp]
  apply av_bound hk
  intro c
  apply av_bound hk
  intro d
  have h₁ := far_segment (e:=e) ha hT hk h a b d
  have h₂ := far_segment (e:=e) ha hT hk h c d b
  have h₃ : 8*α/((T:ℝ)-4) = α*(4/((T:ℝ)-4))+α*(4/((T:ℝ)-4)) := by ring
  linarith

end Debye.Recovery.Cloud
