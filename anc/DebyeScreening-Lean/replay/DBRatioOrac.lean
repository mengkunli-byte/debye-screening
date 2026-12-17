import DBRatioReveal
import DBRatioStripReal
import DBWindGrid
import DBSubVariance

/-! The posterior inequality used by the slit ledger. The estimator
may be any measurable function of the old real pins; its residual
rather than its value is required to be periodic. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open Grid

theorem orac {n : ℕ} {β A : ℝ} (hd : 0<β) (ha : 0≤A)
    {H : Finset (Site n)} (p : Site n) (hp : p∈H)
    (L : Heights n →ₗ[ℝ] ℝ) (g : Heights n → ℝ) (hg : Measurable g)
    (hH : ∀ x y : Heights n,(∀ i∈H,x i=y i) → g x=g y)
    (hper : ∀ x : Heights n, ∀ k : ℤ, L (fun i => x i+2*Real.pi*k) -
      g (fun i => x i+2*Real.pi*k) = L x-g x)
    (hi : Integrable (fun x => (L x-g x)^2) (freeLaw p β A)) :
    (∫ x,L (wipe H x)^2 ∂(ground (box n β A 0 .N) H).law) ≤
      ∫ x,(L x-g x)^2 ∂freeLaw p β A := by
  have hm := strip_unbounded p hd ha (fun x => (L x-g x)^2)
    ((L.continuous_of_finiteDimensional.measurable.sub hg).pow_const _)
    (fun _ => sq_nonneg _) (fun x k => by rw [hper]) hi
  have h := Cross.free_admit hd A H ⟨p,hp⟩
  have he := h.revealed (fun _ => ha) L g hH (strip_meas p)
    (fun x y hxy => by simp [strip,hxy p hp]) (strip_int p hd ha) hm.1
  rw [hm.2,mul_comm (stripZ p β A)] at he
  have hv := le_of_mul_le_mul_right he (stripZ_pos p hd ha)
  rw [LinearReading.repr L] at hv ⊢
  simp only [wipe_sum]
  rw [probe_ground h]
  exact hv

end Debye.Pins
#print axioms Debye.Pins.orac
