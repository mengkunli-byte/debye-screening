import DBCloudRead
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ComplexConjugate Classical
noncomputable section
namespace Debye.Recovery.Cloud
variable {m M J k h T : ℕ} {U V : Plane} {α e : ℝ}
  {X : Type} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [BorelSpace X] {μ : Measure X} [IsGaussian μ] {F : Plane → StrongDual ℝ X}

/-! Recover the phase of a local anchor relative to the whole square by
averaging translates of a real displacement estimator. -/
lemma av_square (hk : 0<k) (f : Square k → ℝ) :
    (av k f)^2 ≤ av k (fun i=>(f i)^2) := by
  have h := av_le (f:=fun i=> 2*av k f*f i)
    (g:=fun i=> (f i)^2 + (av k f)^2) (fun i=>by nlinarith only [sq_nonneg (f i-av k f)])
  rw [av_mul,av_add,av_const hk] at h
  linarith

lemma av_int {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {g : Square k → Y → ℝ}
    (hg : ∀i,Integrable (g i) ν) :
    ∫ f, av k (fun i=>g i f) ∂ν = av k (fun i=>∫ f,g i f ∂ν) := by
  simp only [av]
  rw [integral_finsetSum _ (fun i _=>(hg i).const_mul _)]
  simp only [integral_const_mul]

lemma av_int_sq {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {g : Square k → Y → ℝ}
    (hk : 0<k) (hg : ∀i,MemLp (g i) 2 ν) {C : ℝ}
    (he : ∀i, (∫ f, (g i f)^2 ∂ν) ≤ C) :
    (∫ f, (av k (fun i=>g i f))^2 ∂ν) ≤ C := by
  have hu (i) : Integrable (fun f=>(g i f)^2) ν := (hg i).integrable_sq
  refine le_trans (b:=∫ f, av k (fun i=>(g i f)^2) ∂ν) (integral_mono ?_ ?_ ?_) ?_
  · exact (mix_mem (uniformSquare k) hg).integrable_sq
  · exact integrable_finsetSum _ fun i _=>(hu i).const_mul _
  · exact fun f=>av_square hk (fun i=>g i f)
  rw [av_int (g:=fun i f=>(g i f)^2) hu]
  exact av_bound hk he

def centerErr (F:Plane→StrongDual ℝ X) (k m : ℕ) (U:Plane)
    (P : (Square (4*m)→ℂ)→ℝ) (f:X) :=
  P (obs F m f)-(shiftedMean F k U f-cloudMean F m f)

lemma balance (H : LogCloud μ F (M*k) α e) (ha : 0≤α) (ht : α<2)
    (hj : 0<J) (hM : 0<M) (hJ : k=2^J) (hu : Aligned (M*k) J U) :
    ∃ P : (Square (4*(M*k))→ℂ)→ℝ, Continuous P ∧
      MemLp (centerErr F k (M*k) U P) 2 μ ∧
      (∫ f, (centerErr F k (M*k) U P f)^2 ∂μ) ≤ travelConstant α e*(M:ℝ)^2/J := by
  have hk : 0<k := by rw [hJ]; positivity
  have hkm : k≤M*k := Nat.le_mul_of_pos_left k hM
  choose P hp he using fun i:Square M => H.shift ha ht hj hk hkm (coarse hJ i) hu
  let E (i:Square M) (f:X) := P i (obs F (M*k) f) -
    (shiftedMean F k U f - shiftedMean F k (grid k M i) f)
  have hm (i:Square M) : MemLp (E i) 2 μ :=
    (obs_mem (P i) (hp i)).sub (shifted_mem.sub shifted_mem)
  let B (φ:Square (4*(M*k))→ℂ) := av M fun i=>P i φ
  have hB : centerErr F k (M*k) U B = fun f=>av M (fun i=>E i f) := by
    funext f
    dsimp only [centerErr,B,E]
    rw [av_sub,av_sub (fun _=>shiftedMean F k U f),av_const hM,whole]
  refine ⟨B,by unfold B av;fun_prop,?_⟩
  rw [hB]
  refine ⟨mix_mem (uniformSquare M) hm, av_int_sq hM hm fun i=>?_⟩
  refine (he i).trans_eq ?_
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hk.ne')]

end Debye.Recovery.Cloud
