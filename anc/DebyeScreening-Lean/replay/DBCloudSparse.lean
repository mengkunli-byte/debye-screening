import DBCloudRead
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ComplexConjugate Classical
noncomputable section
namespace Debye.Recovery.Cloud
variable {m M J k h T : ℕ} {U V : Plane} {α e : ℝ}
  {X : Type} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [BorelSpace X] {μ : Measure X} [IsGaussian μ] {F : Plane → StrongDual ℝ X}

/-! A separated sparse horizontal/vertical array of local clouds
makes the residual coherent phase approach one. -/

lemma av_diag {f : Square h→ℝ} (hh : 0<h) (i : Square h) {B D : ℝ}
    (hB : 0≤B) (hi : f i ≤ D) (hj : ∀j, i ≠ j → f j ≤ B) :
    av h f ≤ B+D/(h:ℝ)^2 := by
  refine le_trans (av_le (g:=fun j=>B+(if i=j then D else 0)) ?_) ?_
  · intro j
    split
    · rename_i h; subst j;linarith
    · rename_i h; simpa using hj j h
  rw [av_add,av_const hh]
  simp [av, uniformSquare]; exact le_of_eq (by ring)

def sparsify (μ : Measure X) (F : Plane → StrongDual ℝ X) (k T h : ℕ) :=
  blend h fun i=>localWick μ F k (grid ((T:ℝ)*k) h i)

lemma sparse_mem (μ : Measure X) [IsGaussian μ] (F : Plane → StrongDual ℝ X) :
    MemLp (sparsify μ F k T h) 2 μ := blend_mem fun _=>local_mem .. 

lemma sparse_est (H : LogCloud μ F (T*h*k) α e) (ha : 0≤α) (ht : α<2)
    (hh : 0<h) (hT : 5≤T) (hJ : k=2^J) :
    (∫ f, ‖sparsify μ F k T h f-1‖^2 ∂μ) ≤
      Real.exp (8*α/((T:ℝ)-4)) + localFee α e / (h:ℝ)^2 - 1 := by
  have hk : 0<k := by rw [hJ]; positivity
  have hkm : k≤T*h*k := Nat.le_mul_of_pos_left k (by have : 0<T := (by omega); positivity)
  rw [corr_one (sparse_mem μ F)]
  · gcongr
    rw [sparsify,corr_blend (fun _=>local_mem ..) (fun _=>local_mem ..)]
    apply av_bound hh
    intro i
    refine av_diag hh i (Real.exp_pos _).le ?_ ?_
    · rw [local_mixed H hkm (sparse hJ T i) (sparse hJ T i)]
      exact local_sum ha ht hk
    intro j hj
    rw [local_mixed H hkm (sparse hJ T i) (sparse hJ T j)]
    exact far_sum ha hT hk (spaced (by omega) hk hj)
  rw [sparsify,corr_left (fun _=>local_mem ..) (memLp_const _)]
  simp_rw [local_mean H hk hkm (sparse hJ T _)]
  exact av_const hh _

end Debye.Recovery.Cloud
