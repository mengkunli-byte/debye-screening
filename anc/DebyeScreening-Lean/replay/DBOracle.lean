import DBSensorConvolve
import DBNeumannRisk
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid
open Sensor RealBox
variable {n r : ℕ} {d d₀ z : ℝ}

def targetVariance (d d₀ z bK : ℝ) :=
  readD d (loosen d d₀) bK z d₀

def oracleLaw (b : Site r) (d : ℝ) (hd₀ : 0 < d₀) :=
  Sensor.expand (Order.geom (largeCov b hd₀ (loosen d d₀)))

instance oracle_prob (b : Site r) (d : ℝ) (hd₀ : 0 < d₀) :
    IsProbabilityMeasure (oracleLaw b d hd₀) := by
  have := Order.geom_prob (largeCov b hd₀ (loosen d d₀))
  unfold oracleLaw
  infer_instance

def err (b : Site r) (d : ℝ) (hd₀ : 0 < d₀) (D : ℝ)
    (v : Heights r) (L : ℝ → ℝ) (F : (Site r → ℂ) → ℝ) :=
  ∫⁻ s, ∫⁻ y, ENNReal.ofReal (L (fieldSum v s - F (wrap y))) ∂gaussPi D s ∂oracleLaw b d hd₀

/-- Exact reduction to phase observation of one Gaussian NN array
with fixed site noise; neither the precision nor the noise depends
on n or the block count. There is no mesh or volume limit here. -/
theorem lattice_oracle (hd : 0 < d) (hd₀ : d < d₀) (hd₁ : d₀ < 1) (hz : 0 < z)
    (bK : ℝ) (hn : 16 ≤ n) (w : Site (r*n)) (b : Site r) (v : Heights r)
    {L : ℝ → ℝ} (hL : Admissible L) (hc : Continuous L)
    (hp : Function.Periodic L ((∑ i,v i)*(2*Real.pi))) (hl : ∀ t, 0 ≤ L t)
    {F : (Site r → ℂ) → ℝ} (hF : Measurable F) :
    ENNReal.ofReal (∫ x, L (fieldSum (baseline (collarSet n) v) x)
      ∂freeLaw w d (act d z bK (mesh n))) ≤
    err b d (hd.trans hd₀) (targetVariance d d₀ z bK) v L F := by
  let p : Site n := (⟨0,by omega⟩,⟨0,by omega⟩)
  have h0 : 0 < n := by omega
  have hs := collar_ne h0
  obtain ⟨hδ,hk⟩ := loosen_ok hd hd₀
  let M := patchCov p hs hd hδ
  let V := largeCov b (hd.trans hd₀) (loosen d d₀)
  let a := reading (readingSites n) (act d z bK (mesh n))
  have ht := micro_activity h0 hz bK d
  have he := reading_valid (readingSites n) ht.le
  have hm := Order.geom_prob M
  have hv := Order.geom_prob V
  have hi : ∑ i, baseline (collarSet n) v i = RealBox.source v (fun _ => 1) := by
    rw [baseline_total hs,RealBox.source_apply]
    simp
  have hsym := dominates_patch (readTap r n) (baseline (collarSet n) v) (pivot hs b)
    w hd (RealBox.source v) hi (large_law b (hd.trans hd₀) hδ) (patch_law p hs hd hδ)
    (large_sym b _ _) (patch_sym p hs hd hδ)
    (true_lift hs (collar_size n) (collar_cuts (by omega)) b p w v hd (hd.trans hd₀) hδ hk)
  have hpr : Function.Periodic L ((∑ i, baseline (collarSet n) v i) * (2*Real.pi)) := by
    rwa [baseline_total hs]
  unfold err
  simp_rw [show ∀ s : Heights r, fieldSum v s = RealBox.source v s from fun s =>
    (RealBox.source_apply v s).symm]
  exact gauged_bound (readTap r n) (baseline (collarSet n) v) w _ (fun _ => a) (pivot hs b)
    hd ht.le (fun _ => he.1) (fun _ => he.2) hL hc hpr hl
    (fun _ => patch_law p hs hd hδ)
    (fun _ => reading_control hd hδ hz hd₀ hd₁ hn p bK) (oracleLaw b d (hd.trans hd₀))
    (RealBox.source v) (RealBox.source v).continuous_of_finiteDimensional.measurable F hF hsym

end Debye.Grid

