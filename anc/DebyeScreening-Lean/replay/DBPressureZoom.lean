import DBPressureCurve
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A simultaneous dilation and translation of the physical coordinates.
Both the mark and its cell average are transformed, not just the mesh. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Press
open Grid

variable {r a : ℝ} {q Q : Square} {n : ℕ}

def zoom (o O : Plane) (r : ℝ) (x : Plane) := O + r • (x-o)

lemma zoom_round (o O : Plane) (hr : 0 < r) (x : Plane) :
    zoom O o r⁻¹ (zoom o O r x) = x := by
  unfold zoom
  rw [add_sub_cancel_left,inv_smul_smul₀ hr.ne',add_sub_cancel]

def zoomEquiv (o O : Plane) (r : ℝ) (hr : 0 < r) : Plane ≃ₜ Plane where
  toFun := zoom o O r
  invFun := zoom O o r⁻¹
  left_inv := zoom_round _ _ hr
  right_inv := by
    intro x
    simpa using zoom_round O o (inv_pos.mpr hr) x
  continuous_toFun := by unfold zoom; fun_prop
  continuous_invFun := by unfold zoom; fun_prop

def pull (o O : Plane) (r : ℝ) (hr : 0 < r) (w : Weight) : Weight where
  toFun := fun x => w (zoom o O r x)
  bdd := by obtain ⟨B,hB⟩ := w.bdd; exact ⟨B,fun _ => hB _⟩
  meas := w.meas.comp (zoomEquiv o O r hr).continuous.measurable
  compact := w.compact.comp_homeomorph (zoomEquiv o O r hr)

lemma zoom_inside (hr : 0 < r) (hR : Q.radius = r*q.radius) (x : Plane) :
    zoom q.center Q.center r x ∈ Q.inside ↔ x ∈ q.inside := by
  simp only [Square.inside,mem_ofPred_eq,zoom,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos hr,hR,mul_lt_mul_iff_right₀ hr]

lemma zoom_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o O : Plane) (hr : 0 < r) {s S : Set Plane} (hs : MeasurableSet s)
    (ht : MeasurableSet S) (he : ∀ x,zoom o O r x ∈ S ↔ x ∈ s) (f : Plane → E) :
    (∫ y in S,f y) = r^2 • ∫ x in s,f (zoom o O r x) := by
  rw [← integral_indicator hs,← integral_indicator ht]
  have eq (x : Plane) : s.indicator (fun x => f (zoom o O r x)) x =
      S.indicator f (zoom o O r x) := by
    by_cases h : x ∈ s
    · rw [indicator_of_mem h,indicator_of_mem ((he x).mpr h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt (he x).mp h)]
  simp_rw [eq]
  let g := fun x : Plane => S.indicator f (O + r • x)
  have hz : (∫ x, S.indicator f (zoom o O r x)) = ∫ x, g x := by
    simp only [zoom,sub_eq_add_neg]
    exact integral_add_right_eq_self g (-o)
  rw [hz]
  unfold g
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => S.indicator f (O+x)) r (hR:=hr.le),
    integral_add_left_eq_self (S.indicator f) O]
  have heq : Module.finrank ℝ Plane = 2 := by
    simp [Plane,Module.finrank_prod]
  rw [heq, smul_inv_smul₀ (pow_ne_zero _ hr.ne')]

lemma zoom_edge (c C t x : ℝ) (hr : 0 < r) (a : ℝ) :
    C+r*(x-c) ∈ Ico (C+t*(r*a)-r*a/2) (C+t*(r*a)+r*a/2) ↔
    x ∈ Ico (c+t*a-a/2) (c+t*a+a/2) := by
  simp only [mem_Ico]
  constructor
  · rintro ⟨h,h'⟩
    constructor
    · apply le_of_mul_le_mul_left _ hr; linarith
    · apply lt_of_mul_lt_mul_left _ hr.le; linarith
  · rintro ⟨h,h'⟩
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h hr.le]
    · linarith only [mul_lt_mul_of_pos_left h' hr]

lemma zoom_cell (o O : Plane) (hr : 0 < r) (a : ℝ) (i : Site n) (x : Plane) :
    zoom o O r x ∈ cell O (r*a) i ↔ x ∈ cell o a i :=
  and_congr (zoom_edge o.1 O.1 _ x.1 hr a) (zoom_edge o.2 O.2 _ x.2 hr a)

lemma zoom_mark (o O : Plane) (hr : 0 < r) (ha : 0 < a) (d bK : ℝ)
    (x : Heights n) (u : Weight) :
    mark O (r*a) d bK x u = r^(2-d) • mark o a d bK x (pull o O r hr u) := by
  rw [mark,mark,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zoom_integral o O hr (measurable_cell _ _ _) (measurable_cell _ _ _)
    (zoom_cell o O hr a i) u.toFun,amp_rescale ha hr,smul_mul_assoc,
    smul_smul,smul_smul]
  rw [sub_eq_add_neg (2:ℝ) d,Real.rpow_add hr,Real.rpow_two,
    show r^(-d) * amplitude d bK a * r^2 = r^2 * r^(-d) * amplitude d bK a by ring]
  rfl

end Debye.Press
