import DBRatioSlitGreen
import DBRatioPhaseSq
import DBRatioGap
/-! Full-density and point-response budgets with arbitrary masks along slits. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Onsager Pins
variable {m : ℕ} {d q a bK Y C Z : ℝ}
  {μ : Measure (Heights m)} [IsProbabilityMeasure μ] {B : Site m → ℝ}


structure Quota (μ : Measure (Heights m)) (B : Site m → ℝ)
    (d q a bK Y C : ℝ) : Prop where
  pos : 0 < d
  margin : d < q
  frac : 1+d ≤ q+q
  step : 0 < a
  bound : 0 ≤ Y
  cost : 0 ≤ C
  rows : Rows siteMass B (kernel q) C
  mark : BareMajorant μ 0 a d bK B (kernel q) Y (d/q)

def ceiling (d q Y C Z : ℝ) :=
  1 + |expBound (Z*Y*(C+1)^(d/q)) (d/q) 2|

lemma ceiling_one (d q Y C Z : ℝ) : 1 ≤ ceiling d q Y C Z :=
  le_add_of_nonneg_right (abs_nonneg _)

def raw (b : Site m → ℂ) (x : Heights m) := (wave b x).re

lemma raw_cont (b : Site m → ℂ) : Continuous (raw b) :=
  Complex.continuous_re.comp (wave_cont b)

variable (h : Quota μ B d q a bK Y C)
include h

lemma Quota.energy (hZ : 0 ≤ Z) {b : Site m → ℂ}
    (hb : ∀ i,‖b i‖ ≤ amplitude d bK a * (Z * siteMass i)) :
    SqBound μ (fun x => Real.exp (raw b x)) (ceiling d q Y C Z) := by
  have hq := h.pos.trans h.margin
  have ht := (div_lt_one hq).mpr h.margin
  have hy := h.bound
  have hc := h.cost
  have hv := exp_of_bound (μ:=μ) (wave_cont b).measurable
    (fun k => ⟨wave_int b _,wave_plain h.step h.rows hZ hy
      (div_nonneg h.pos.le hq.le) ht.le h.mark b hb k⟩)
    (by positivity) ht (by norm_num : (0:ℝ)<2)
  have hme := (raw_cont b).rexp.measurable
  have hpt (x : Heights m) : Real.exp (raw b x) ^ 2 ≤ Real.exp (2 * ‖wave b x‖) := by
    rw [sq,←Real.exp_add,←two_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num))
  have hi : Integrable (fun x => Real.exp (raw b x) ^ 2) μ := hv.1.mono'
    (hme.pow_const _).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hpt x)
  refine ⟨zero_le_one.trans (ceiling_one _ _ _ _ _),
    (memLp_two_iff_integrable_sq hme.aestronglyMeasurable).2 hi,
    (integral_mono hi hv.1 hpt).trans (hv.2.trans ?_)⟩
  exact le_trans (le_trans (le_abs_self _) (le_add_of_nonneg_left zero_le_one))
    (le_self_pow₀ (ceiling_one d q Y C Z) (by decide : 2 ≠ 0))

lemma Quota.floor (hZ : 0 ≤ Z) {b : Site m → ℂ}
    (hb : ∀ i,‖b i‖ ≤ amplitude d bK a * (Z * siteMass i)) :
    1 ≤ ceiling d q Y C Z * (∫ x,Real.exp (raw b x) ∂μ) := by
  apply denominator (raw b) (h.energy hZ hb)
  have hr : (fun x => -(raw b x)) = raw (-b) := by
    funext x
    simp [raw,wave,neg_mul]
  rw [show (fun x => Real.exp (-(raw b x))) = (fun x => Real.exp (raw (-b) x)) from
    funext fun x => congrArg Real.exp (congrFun hr x)]
  exact h.energy hZ (fun i => by simpa using hb i)

theorem Quota.point (hZ : 0 ≤ Z) {b : Site m → ℂ} (v : Site m)
    (hb : ∀ i,‖b i‖ ≤ amplitude d bK a * (Z * pointLoad v i * siteMass i)) :
    SqBound μ (raw b) (Y * Z * (3*C)) := by
  have hq0 := (h.pos.trans h.margin).le
  have hy := h.bound
  have hc := h.cost
  refine SqBound.less (f:=fun x => ‖wave b x‖) ?_ (raw_cont b).measurable
    (fun _ => Complex.abs_re_le_norm _)
  refine ⟨by positivity,(memLp_two_iff_integrable_sq
    (wave_cont b).norm.aestronglyMeasurable).2 (wave_int b 2),?_⟩
  apply (wave_moment h.step h.rows h.mark b (fun i => Z * pointLoad v i)
    (fun i => mul_nonneg hZ (zero_le_one.trans (pointLoad_one _ _))) hb 1).trans
  apply (mul_le_mul_of_nonneg_left (pair_terms h.rows v (pointLoad v) h.pos h.margin h.frac
    (pointLoad_one v) (pointLoad_pow hq0 v) hZ) (by positivity : 0 ≤ Y^(1+1))).trans
  change Y^2*(Z^2*(8*C^2)) ≤ _
  linarith only [sq_nonneg (Y*Z*C)]

end Debye.Slits
