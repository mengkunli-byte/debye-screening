import DBRatioMask
import DBRatioClipped
import DBRatioPatchCost

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Onsager Pins
variable {m : ℕ} {d q a bK Y C Z : ℝ}
  {μ : Measure (Heights m)} [IsProbabilityMeasure μ] {B : Site m → ℝ}


lemma marked_bound {α : Heights m}
    (ha : ∀ i, |α i| ≤ amplitude d bK a * (Z*siteMass i)) (θ : Heights m) :
    ∀ i, ‖marked α θ i‖ ≤ amplitude d bK a * (Z*siteMass i) := by
  intro i
  rw [marked,norm_mul,Complex.norm_real,Real.norm_eq_abs,phase_norm,mul_one]
  exact ha i

theorem Quota.window {ι : Type} [Fintype ι] (h : Quota μ B d q a bK Y C)
    (hZ : 0 ≤ Z) {α : Heights m}
    (ha : ∀ i, |α i| ≤ amplitude d bK a * (Z*siteMass i))
    (w : ι → ℝ) (hw : ∀ p,0 ≤ w p)
    (φ : (ι → ℝ) → Heights m)
    (hφ : ∀ p x y,(∀ j,j≠p → x j=y j) → ∃ v : Site m, ∀ i,
       |φ x i-φ y i| ≤ 16*(w p * |x p-y p|)*pointLoad v i) :
    PhaseWindow w (ceiling d q Y C Z) (tiltBill d q Y C Z)
      (fun x => ∫ u, Real.exp (raw (marked α (φ x)) u) ∂μ) := by
  refine ⟨fun x => (h.energy hZ (marked_bound ha (φ x))).first,
    fun x => h.floor hZ (marked_bound ha _),?_⟩
  intro p x y hxy
  obtain ⟨v,hv⟩ := hφ p x y hxy
  rw [mul_assoc (tiltBill _ _ _ _ _)]
  refine h.change hZ (marked_bound ha _) (marked_bound ha _) v
    (mul_nonneg (hw p) (abs_nonneg _)) ?_
  intro i
  have hh := zero_le_one.trans (pointLoad_one v i)
  rw [marked,marked,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (ha i) ((phase_close _ _).trans
    (mul_le_mul_of_nonneg_left (hv i) (by norm_num))) (norm_nonneg _)
    ((abs_nonneg _).trans (ha i))).trans_eq ?_
  ring

end Debye.Slits
