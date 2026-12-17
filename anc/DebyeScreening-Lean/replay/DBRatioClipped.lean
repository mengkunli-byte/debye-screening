import DBRatioQuota

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Onsager Pins
variable {m : ℕ} {d q a bK Y C Z : ℝ}
  {μ : Measure (Heights m)} [IsProbabilityMeasure μ] {B : Site m → ℝ}


def tiltBill (d q Y C Z : ℝ) := Y * (32 * Z) * (3*C) *
  (ceiling d q Y C Z + ceiling d q Y C Z)

lemma tiltBill_nn (hy : 0 ≤ Y) (hc : 0 ≤ C) (hz : 0 ≤ Z) :
    0 ≤ tiltBill d q Y C Z := by
  have hh := ceiling_one d q Y C Z
  unfold tiltBill
  have : 0 ≤ ceiling d q Y C Z := zero_le_one.trans hh
  positivity

theorem Quota.change (h : Quota μ B d q a bK Y C) (hZ : 0 ≤ Z)
    {u v : Site m → ℂ}
    (hu : ∀ i, ‖u i‖ ≤ amplitude d bK a * (Z*siteMass i))
    (hv : ∀ i, ‖v i‖ ≤ amplitude d bK a * (Z*siteMass i))
    (p : Site m) {r : ℝ} (hr : 0 ≤ r)
    (hδ : ∀ i, ‖u i - v i‖ ≤ amplitude d bK a * (32*Z*r*pointLoad p i*siteMass i)) :
    |(∫ x,Real.exp (raw u x) ∂μ) - ∫ x,Real.exp (raw v x) ∂μ| ≤ tiltBill d q Y C Z*r := by
  have hx := h.energy hZ hu
  have hy := h.energy hZ hv
  have hd := h.point (b:=u-v) (show 0 ≤ 32*Z*r by positivity) p hδ
  rw [show raw (u-v) = fun x => raw u x - raw v x by
    funext x; simp [raw,wave,sub_mul,sum_sub_distrib]] at hd
  let f : Heights m → ℝ := fun _ => 1
  have hx' : SqBound μ (fun x => Real.exp (raw u x)*f x) (ceiling d q Y C Z) := by
    simpa [f] using hx
  have hy' : SqBound μ (fun x => Real.exp (raw v x)*f x) (ceiling d q Y C Z) := by
    simpa [f] using hy
  have ho := weight_gap (f:=f) (u:=raw u) (v:=raw v) hx' hy' hd
  simp only [f,mul_one] at ho
  exact ho.trans_eq (by unfold tiltBill;ring)

end Debye.Slits
