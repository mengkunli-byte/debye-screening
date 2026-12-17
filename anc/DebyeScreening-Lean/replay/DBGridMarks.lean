import DBGrid
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Mesh observables for measurable weight functions. The normalization uses
the Lebesgue mass of each half-open cell, not samples of a Borel representative. -/

open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Grid
variable {n : ℕ}

def cell (o : Plane) (a : ℝ) (i : Site n) : Set Plane :=
  Set.Ico ((location o a i).1-a/2) ((location o a i).1+a/2) ×ˢ
  Set.Ico ((location o a i).2-a/2) ((location o a i).2+a/2)

lemma measurable_cell (o : Plane) (a : ℝ) (i : Site n) :
    MeasurableSet (cell o a i) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma cell_finite (o : Plane) (a : ℝ) (i : Site n) :
    volume (cell o a i) < ⊤ := by
  rw [cell, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma cell_area (o : Plane) {a : ℝ} (ha : 0 ≤ a) (i : Site n) :
    volume.real (cell o a i) = a^2 := by
  rw [cell, Measure.volume_eq_prod ℝ ℝ, measureReal_prod_prod, Real.volume_real_Ico,
    Real.volume_real_Ico]
  have h (x : ℝ) : x + a/2 - (x-a/2) = a := by ring
  rw [h, h, max_eq_left ha, sq]

theorem cell_int (o : Plane) (a : ℝ) (w : Weight) (i : Site n) :
    IntegrableOn w.toFun (cell o a i) := by
  obtain ⟨C,hC⟩ := w.bdd
  exact IntegrableOn.of_bound (cell_finite o a i) w.meas.aestronglyMeasurable C
    (Eventually.of_forall hC)

def cellMean (o : Plane) (a : ℝ) (w : Weight) (i : Site n) : ℂ :=
  (a^2)⁻¹ • ∫ y in cell o a i, w y

theorem cellMean_le (o : Plane) {a : ℝ} (ha : 0 < a) {w : Weight} {B : ℝ}
    (hb : ∀ y, ‖w y‖ ≤ B) (i : Site n) :
    ‖cellMean o a w i‖ ≤ B := by
  have hp : 0 < a^2 := sq_pos_of_pos ha
  rw [cellMean, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp, mul_comm]
  have h := norm_setIntegral_le_of_norm_le_const (f := w.toFun) (cell_finite o a i)
    (fun y _ => hb y)
  rwa [cell_area o ha.le i] at h

def amplitude (d bK a : ℝ) : ℝ := Real.exp (bK/2) * a^(-d)

def mark (o : Plane) (a d bK : ℝ) (x : Heights n) (w : Weight) : ℂ :=
  ∑ i, amplitude d bK a • ((∫ y in cell o a i, w y) * phase (x i))

def sample (o : Plane) (a d bK : ℝ) (x : Heights n) : Sample :=
  (screen o a x, mark o a d bK x)

theorem mark_congr (o : Plane) (a d bK : ℝ) (x : Heights n)
    {w v : Weight} (h : w.toFun =ᵐ[volume] v.toFun) :
    mark o a d bK x w = mark o a d bK x v := by
  apply sum_congr rfl
  intro i _
  rw [integral_congr_ae (ae_restrict_of_ae h)]

theorem mark_eq_average (o : Plane) {a : ℝ} (ha : 0 < a)
    (d bK : ℝ) (x : Heights n) (w : Weight) :
    mark o a d bK x w =
      (a^2 * amplitude d bK a) • ∑ i, cellMean o a w i * phase (x i) := by
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  rw [cellMean, smul_mul_assoc, smul_smul, mul_comm (a^2), mul_assoc,
    mul_inv_cancel₀ (sq_pos_of_pos ha).ne', mul_one]

theorem mark_continuous (o : Plane) (a d bK : ℝ) (w : Weight) :
    Continuous (fun x : Heights n => mark o a d bK x w) := by
  unfold mark phase
  fun_prop

theorem sample_measurable (o : Plane) (a d bK : ℝ) :
    Measurable (sample (n := n) o a d bK) :=
  (measurable_screen o a).prodMk (Measurable.of_eval fun w =>
    (mark_continuous o a d bK w).measurable)

theorem mark_le (o : Plane) {a : ℝ} (ha : 0 < a) (d bK : ℝ) (x : Heights n)
    {w : Weight} {B : ℝ} (hb : ∀ y, ‖w y‖ ≤ B) :
    ‖mark o a d bK x w‖ ≤ a^2 * amplitude d bK a * (n^2 * B) := by
  have hp : 0 < a^2 * amplitude d bK a := by unfold amplitude; positivity
  rw [mark_eq_average o ha, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ hp.le
  refine (norm_sum_le _ _).trans ?_
  have h (i : Site n) (_ : i ∈ univ) : ‖cellMean o a w i * phase (x i)‖ ≤ B := by
    rw [norm_mul, phase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact cellMean_le o ha hb i
  simpa [Site, sq] using sum_le_sum h

theorem amp_rescale {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (d bK : ℝ) :
    amplitude d bK (r*a) = r^(-d) * amplitude d bK a := by
  rw [amplitude, amplitude, Real.mul_rpow hr.le ha.le]
  ring

theorem activity_rescale {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (d bK z : ℝ) :
    z * (r*a)^2 * amplitude d bK (r*a) =
      (z * r^(2-d)) * a^2 * amplitude d bK a := by
  rw [amp_rescale ha hr, sub_eq_add_neg (2:ℝ) d, Real.rpow_add hr,
    Real.rpow_two]
  ring

end Debye.Grid

