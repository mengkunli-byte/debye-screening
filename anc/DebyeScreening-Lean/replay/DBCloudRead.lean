import DBCloudWick
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ComplexConjugate Classical
noncomputable section
namespace Debye.Recovery.Cloud
variable {m M J k h T : ℕ} {U V : Plane} {α e : ℝ}
  {X : Type} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [BorelSpace X] {μ : Measure X} [IsGaussian μ] {F : Plane → StrongDual ℝ X}

def localWick (μ : Measure X) (F : Plane → StrongDual ℝ X) (k : ℕ) (U : Plane) :=
  blend k (fun a=>wick μ (dip F k U a))

lemma local_mem (μ : Measure X) [IsGaussian μ] (F : Plane → StrongDual ℝ X) :
    MemLp (localWick μ F k U) 2 μ := blend_mem fun _=>wick_mem .. 

lemma local_mean (H : LogCloud μ F m α e) (hk : 0<k) (hkm : k≤m)
    (hu : Aligned m J U) : corr μ (localWick μ F k U) (fun _=>1)=1 := by
  rw [localWick,corr_left (fun _=>wick_mem ..) (memLp_const _)]
  simp_rw [wick_mean (dip_center H hkm hu _)]
  exact av_const hk _

lemma local_mixed (H : LogCloud μ F m α e) (hkm : k≤m)
    (hu : Aligned m J U) (hv : Aligned m J V) :
    corr μ (localWick μ F k U) (localWick μ F k V) =
      av k (fun a=>av k fun b=>Real.exp (bracket α e k U V a b)) := by
  rw [localWick,localWick,corr_blend (fun _=>wick_mem ..) (fun _=>wick_mem ..)]
  simp_rw [wick_mixed (dip_center H hkm hu _) (dip_center H hkm hv _),
      dip_cov H hkm hu hv]

lemma local_sq (H : LogCloud μ F m α e) (ha : 0≤α) (ht : α<2)
    (hk : 0<k) (hkm : k≤m) (hu : Aligned m J U) :
    (∫ f, ‖localWick μ F k U f‖^2 ∂μ) ≤ localFee α e := by
  rw [←corr_self (local_mem μ F),local_mixed H hkm hu hu]
  exact local_sum ha ht hk

def sensor (μ : Measure X) (F : Plane → StrongDual ℝ X)
    (hkm : k≤m) (hu : Aligned m J U) (φ : Square (4*m) → ℂ) : ℂ :=
  ∑ a:Square k, uniformSquare k a •
    Real.exp (Var[⇑(dip F k U a);μ]/2) • φ (site_cloud hkm hu a).choose

omit [BorelSpace X] in
lemma sensor_cont (μ : Measure X) (F : Plane → StrongDual ℝ X)
    (hkm : k≤m) (hu : Aligned m J U) : Continuous (sensor μ F hkm hu) := by
  unfold sensor; fun_prop

omit [BorelSpace X] in
lemma sensor_obs (μ : Measure X) (F : Plane → StrongDual ℝ X)
    (hk : 0<k) (hkm : k≤m) (hu : Aligned m J U) (f : X) :
    sensor μ F hkm hu (obs F m f) =
      localWick μ F k U f * atPhase (shiftedMean F k U f-F 0 f) := by
  simp only [sensor, localWick,blend,sum_mul,wick,obs]
  apply sum_congr rfl
  intro i _
  have hi : grid 1 (4*m) (site_cloud hkm hu i).choose = place k U i :=
    (site_cloud hkm hu i).choose_spec
  rw [hi,smul_mul_assoc,smul_mul_assoc,←phase_add,dip_apply hk]
  ring_nf
end Debye.Recovery.Cloud
