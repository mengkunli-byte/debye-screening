import DBCloudChoice
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ComplexConjugate Classical
noncomputable section
namespace Debye.Recovery.Cloud
variable {m M J k h T : ℕ} {U V : Plane} {α e : ℝ}
  {X : Type} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [BorelSpace X] {μ : Measure X} [IsGaussian μ] {F : Plane → StrongDual ℝ X}

def gauge (F : Plane → StrongDual ℝ X) (m : ℕ) (f:X) := atPhase (cloudMean F m f - F 0 f)

lemma gauge_mem (F : Plane → StrongDual ℝ X) (m : ℕ) : MemLp (gauge F m) 2 μ := by
  refine MemLp.of_bound (by unfold gauge atPhase cloudMean;fun_prop) 1 ?_
  exact Filter.Eventually.of_forall fun f=>(phase_norm _).le

omit [BorelSpace X] in
lemma combine (μ : Measure X) (F : Plane → StrongDual ℝ X)
    (hk : 0<k) (hkm : k≤m) (hu : Aligned m J U)
    (P : (Square (4*m) → ℂ) → ℝ) (f : X) :
    ‖sensor μ F hkm hu (obs F m f) * atPhase (-P (obs F m f)) -
      localWick μ F k U f * gauge F m f‖ ≤
      2 * ‖localWick μ F k U f‖ * |centerErr F k m U P f| := by
  rw [sensor_obs μ F hk hkm hu, gauge, mul_assoc,←phase_add,←mul_sub,norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (phase_diff _ _) (norm_nonneg _)) ?_
  unfold centerErr
  rw [mul_left_comm,show shiftedMean F k U f - F 0 f + -P (obs F m f) -
      (cloudMean F m f-F 0 f) = -(P (obs F m f) -
       (shiftedMean F k U f - cloudMean F m f)) by ring,abs_neg,mul_assoc]

theorem produce (H : LogCloud μ F (T*h*k) α e) (ha : 0≤α) (ht : α<2)
    (hT : 5≤T) (hh : 0<h) (hj : 0<J) (hJ : k=2^J) {r B ε : ℝ} (hr : 0<r)
    (hb : Real.exp (8*α/((T:ℝ)-4)) + localFee α e / (h:ℝ)^2 - 1 ≤ B)
    (hd : travelConstant α e*((T*h:ℕ):ℝ)^2/J ≤ B)
    (hl : r*localFee α e+(1/r)*B+(r+(1/r)*B) ≤ ε) :
    ∃ P : (Square (4*(T*h*k)) → ℂ) → ℂ, Measurable P ∧
        (∫⁻ f, ENNReal.ofReal ‖P (obs F (T*h*k) f) - gauge F (T*h*k) f‖ ∂μ) ≤
          ENNReal.ofReal ε := by
  have hk : 0<k := by rw [hJ]; positivity
  have hM : 0<T*h := by have : 0<T := (by omega); positivity
  have hkm : k≤T*h*k := Nat.le_mul_of_pos_left k hM
  let U (i : Square h) := grid ((T:ℝ)*k) h i
  have hu (i : Square h) : Aligned (T*h*k) J (U i) := sparse hJ T i
  choose P hp hm he using fun i=>balance H ha ht hj hM hJ (hu i)
  let Q (i : Square h) (φ : Square (4*(T*h*k)) → ℂ) :=
    sensor μ F hkm (hu i) φ * atPhase (-P i φ)
  have hQ (i) : Continuous (Q i) := (sensor_cont μ F hkm (hu i)).mul
    (by unfold atPhase; fun_prop)
  have hc : Continuous (blend h Q) := by unfold blend; fun_prop
  let g := gauge F (T*h*k)
  have hg : MemLp g 2 μ := gauge_mem F (T*h*k)
  refine ⟨blend h Q,hc.measurable,?_⟩
  have hi : Integrable (fun f => ‖blend h Q (obs F (T*h*k) f) - g f‖) μ :=
    ((obs_mem _ hc).sub hg).norm.integrable (by norm_num)
  rw [←ofReal_integral_eq_lintegral_ofReal hi
       (Filter.Eventually.of_forall fun _=>norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (assemble hh hr (g:=g)
      (fun f=>phase_norm _) hg (Q:=fun i f=>Q i (obs F (T*h*k) f))
      (fun i=>obs_mem _ (hQ i)) (Z:=fun i=>localWick μ F k (U i))
      (fun i=>local_mem ..) hm
      (fun i f=>combine μ F hk hkm (hu i) (P i) f)
      (fun i=>local_sq H ha ht hk hkm (hu i))
      (fun i=>(he i).trans hd) ((sparse_est H ha ht hh hT hJ).trans hb)) hl

end Debye.Recovery.Cloud

namespace Debye.Recovery
/-- A local measurable absolute-angle predictor at any required resolution.
The number of selected blocks, spacing, and dyadic averaging depth are
fixed before the ambient Gaussian space and its linear map are specified. -/
theorem angle_forecast {α e : ℝ} (ha : 0≤α) (ht : α<2) : AngleForecast α e := by
  intro ε hε J
  obtain ⟨T,h,j,r,B,hT,hh,hj,hJ,hr,hb,hd,hl⟩ := Cloud.arithmetic ha ht e hε J
  have : 0<T := by omega
  refine ⟨T*h*2^j,by positivity, dvd_mul_of_dvd_right (pow_dvd_pow 2 hJ) _,
    fun {_} _ _ _ _ {_} _ {_} H=>Cloud.produce H ha ht hT hh hj rfl hr hb hd hl⟩

#print axioms angle_forecast
end Debye.Recovery
