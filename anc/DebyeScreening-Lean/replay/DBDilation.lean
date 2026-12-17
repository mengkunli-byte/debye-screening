import DBLaplacian
import DBFinite
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Positive planar dilation, with the Jacobian absorbed by the real
test functions and kept explicit for vertices. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Dilation

variable (r : ℝ) (hr : 0 < r)

def box (q : Square) : Square := ⟨r • q.center,r*q.radius,mul_pos hr q.pos⟩

def pull (f : Test) : Test :=
  ⟨fun x => f.1 (r⁻¹ • x), f.2.1.comp (contDiff_id.const_smul _),
    f.2.2.comp_smul (inv_ne_zero hr.ne')⟩

def test (f : Test) : Test := (pull r hr f).scale (r^2)⁻¹

def unscaled (w : Weight) : Weight where
  toFun x := w (r⁻¹ • x)
  bdd := let ⟨A,h⟩ := w.bdd; ⟨A,fun x => h _⟩
  meas := w.meas.comp (by fun_prop : Measurable (fun x : Plane => r⁻¹ • x))
  compact := w.compact.comp_smul (inv_ne_zero hr.ne')

def weight (d : ℝ) (w : Weight) : Weight where
  toFun x := r^(d-2) • w (r⁻¹ • x)
  bdd := by
    obtain ⟨C,hC⟩ := w.bdd
    refine ⟨‖r^(d-2)‖*C,fun x => (norm_smul_le _ _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  meas := (measurable_const (a:=r^(d-2))).smul (unscaled r hr w).meas
  compact := by
    refine HasCompactSupport.of_support_subset_isCompact (unscaled r hr w).compact ?_
    intro x hx
    apply subset_tsupport
    exact fun h => hx (by change r^(d-2) • unscaled r hr w x = 0; rw [h,smul_zero])

def map (d : ℝ) (a : Sample) : Sample :=
  (fun f => a.1 (test r hr f),fun w => a.2 (weight r hr d w))

lemma measurable_map (d : ℝ) : Measurable (map r hr d) :=
  (Measurable.of_eval fun f => measurable_eval (test r hr f)).prodMk
    (Measurable.of_eval fun w => (measurable_pi_apply (weight r hr d w)).comp measurable_snd)

include hr in
lemma mul_norm (x y : Plane) : ‖r • x - r • y‖ = r * ‖x-y‖ := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]

lemma inside (q : Square) (x : Plane) : r • x ∈ (box r hr q).inside ↔ x ∈ q.inside := by
  change ‖r • x - r • q.center‖ < r*q.radius ↔ _
  rw [mul_norm r hr,mul_lt_mul_iff_right₀ hr]
  rfl

lemma closed (q : Square) (x : Plane) : r • x ∈ (box r hr q).closed ↔ x ∈ q.closed := by
  change ‖r • x - r • q.center‖ ≤ r*q.radius ↔ _
  rw [mul_norm r hr,mul_le_mul_iff_right₀ hr]
  rfl

lemma core (q : Square) (x : Plane) (ε : ℝ) :
    r • x ∈ (box r hr q).core (r*ε) ↔ x ∈ q.core ε := by
  change ‖r • x - r • q.center‖ + r*ε < r*q.radius ↔ _
  rw [mul_norm r hr,← mul_add,mul_lt_mul_iff_right₀ hr]
  rfl

lemma inside' (q : Square) (x : Plane) : x ∈ (box r hr q).inside ↔ r⁻¹ • x ∈ q.inside := by
  simpa only [smul_inv_smul₀ hr.ne'] using inside r hr q (r⁻¹ • x)

lemma window (q : Square) : unscaled r hr q.window = (box r hr q).window := by
  suffices h : (unscaled r hr q.window).toFun = (box r hr q).window.toFun by
    generalize unscaled r hr q.window = w at *
    generalize (box r hr q).window = u at *
    cases w;cases u;congr 1
  funext x
  by_cases h : x ∈ (box r hr q).inside
  · simp [unscaled,Square.window,h,(inside' r hr q x).mp h]
  · simp [unscaled,Square.window,h,mt (inside' r hr q x).mpr h]

lemma exhaustion : Tendsto (box r hr) Square.exhaust Square.exhaust := by
  have ht : Tendsto Square.clearance Square.exhaust atTop := tendsto_comap
  apply tendsto_comap_iff.mpr
  refine (ht.const_mul_atTop hr).congr ?_
  intro q
  simp only [Function.comp_apply,Square.clearance,box,norm_smul,
    Real.norm_eq_abs,abs_of_pos hr,mul_sub]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

include hr in
lemma integral_scale (f : Plane → E) :
    (∫ x, f (r⁻¹ • x)) = r^2 • ∫ x, f x := by
  simpa [Plane,Module.finrank_prod] using
    (volume : Measure Plane).integral_comp_inv_smul_of_nonneg f hr.le

include hr in
lemma region_scale {U W : Set Plane} (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hWU : ∀ x, r • x ∈ W ↔ x ∈ U) (f : Plane → E) :
    (∫ x in W, f (r⁻¹ • x)) = r^2 • ∫ x in U, f x := by
  rw [← integral_indicator hW,← integral_indicator hU,← integral_scale r hr]
  have h (x : Plane) : x ∈ W ↔ r⁻¹ • x ∈ U := by
    simpa only [smul_inv_smul₀ hr.ne'] using hWU (r⁻¹ • x)
  congr 1
  funext x
  by_cases hx : x ∈ W
  · rw [indicator_of_mem hx,indicator_of_mem ((h x).mp hx)]
  · rw [indicator_of_notMem hx,indicator_of_notMem (mt (h x).mpr hx)]

lemma open_inside (q : Square) : MeasurableSet q.inside :=
  (isOpen_lt (by fun_prop) continuous_const : IsOpen q.inside).measurableSet

lemma integral_in (q : Square) (f : Plane → E) :
    (∫ x in (box r hr q).inside, f (r⁻¹ • x)) = r^2 • ∫ x in q.inside,f x :=
  region_scale r hr (open_inside q) (open_inside _) (inside r hr q) f

lemma average_in (q : Square) (f : Plane → ℝ) :
    (⨍ x in (box r hr q).inside, f (r⁻¹ • x)) = ⨍ x in q.inside, f x := by
  have h := integral_in r hr q (fun _ => (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,mul_one] at h
  rw [average_eq,average_eq,integral_in r hr q f]
  simp only [Measure.real,Measure.restrict_apply_univ,smul_eq_mul] at h ⊢
  rw [h,mul_inv_rev,← mul_assoc]
  field_simp

lemma neutral (f : Test) (h : Debye.neutral f) : Debye.neutral (test r hr f) := by
  change (∫ x, (r^2)⁻¹ * f.1 (r⁻¹ • x)) = 0
  rw [integral_const_mul,integral_scale r hr f.1,show (∫ x,f.1 x) = 0 from h,smul_zero,mul_zero]

end Debye.Dilation
