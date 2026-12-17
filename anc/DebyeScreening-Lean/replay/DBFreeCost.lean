import DBFreeCalibration

/-!
# From disjoint periodic comparisons to joint sparsity

The product comparison is tested only on nonnegative bounded periodic
functions of separated cores. Neither the fields nor the marks in
different ambient boxes are assumed independent.
-/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Debye.Cross
open RealBox

variable {d n R : ℕ} (B : RealBox (Grid.Site d)) {o x : Cell}
    {T C K p : ℝ} {E : Finset (Grid.Site d)} {μ : Measure (Grid.Heights d)}

lemma raw_int (h : B.Grounded) [IsFiniteMeasure μ] :
    Integrable (fun v => raw B o R x (principalLift E T v)) μ := by
  refine (integrable_const (1:ℝ)).mono'
    ((raw_meas B).comp principalLift_meas).aestronglyMeasurable ?_
  filter_upwards with v
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (raw_bounds B h _).1]
  exact (raw_bounds B h _).2

theorem free_cost (h : B.Grounded) [IsFiniteMeasure μ] (hT : 0 < T)
    (ht : Tile n (R^2) (gridTiles d o R))
    (hx : x ∈ square n) (he : core d o R x ⊆ E) (hχ : NeutralChi μ E C) :
    (∫ v, watch B o R n (gridTiles d o R) (R^2) T x v ∂μ) ≤
      (∫ v, raw B o R x (principalLift E T v) ∂μ) + μ.real (compass T E) +
        9*(C/(R:ℝ)^2)/(T/2)^2 := by
  let W := fun y v => (mean (gridTiles d o R y) v - mean E v)^2
  have hb (y) (hy : y ∈ ringAt x n) : Integrable (W y) μ ∧
      (∫ v, W y v ∂μ) ≤ C/(R:ℝ)^2 := by
    obtain ⟨hu,hy'⟩ := ring_in hy
    have h₀ := ht.size y hy'
    have h₁ : gridTiles d o R y ⊆ E := fun i hi =>
      he (mem_filter.mpr ⟨mem_univ _,tile_in hi hu⟩)
    have h₂ := hχ.diff (ht.pos.trans_eq h₀.symm) h₁
    rw [h₀,Nat.cast_pow] at h₂
    exact h₂
  let U := fun v => (∑ y ∈ ringAt x n, W y v)/(T/2)^2
  have hw := integrable_finsetSum (ringAt x n) (fun y hy => (hb y hy).1)
  have hU : Integrable U μ := hw.div_const _
  have hh : (∫ v, U v ∂μ) ≤ 9*(C/(R:ℝ)^2)/(T/2)^2 := by
    unfold U
    rw [integral_div,integral_finsetSum _ (fun y hy => (hb y hy).1)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (sum_le_sum (g:=fun _ => C/(R:ℝ)^2) (fun y hy => (hb y hy).2)).trans
    rw [sum_const,nsmul_eq_mul]
    have hs : (ringAt x n).card ≤ 9 :=
      (card_le_card inter_subset_left).trans (near_size x)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
      (div_nonneg hχ.nonneg (sq_nonneg _))
  have hr : Integrable (fun v => raw B o R x (principalLift E T v)) μ := raw_int B h
  have hi : Integrable ((compass T E).indicator (1 : Grid.Heights d → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator compass_meas
  apply (integral_mono_of_nonneg (ae_of_all _ fun v => (watch_range B h v).1)
    ((hr.add hi).add hU) (ae_of_all _ (raw_cost B h hT ht hx))).trans
  rw [integral_add' (hr.add hi) hU,integral_add' hr hi, integral_indicator_one compass_meas]
  exact add_le_add_right hh _

def CompareCore (o : Cell) (R n : ℕ) (T K : ℝ)
    (ν : Cell → Measure (Grid.Heights d)) : Prop :=
  ∀ F ⊆ square n, Apart F → ∀ f : Cell → Grid.Heights d → ℝ,
    (∀ x ∈ F, PeriodicCore o R T x (f x)) →
    (∫ v, ∏ x ∈ F, f x v ∂B.law) ≤ ∏ x ∈ F, K*(∫ v, f x v ∂ν x)

variable {ν : Cell → Measure (Grid.Heights d)}

theorem control (h : B.Grounded) (hT : 0 < T)
    (ht : Tile n (R^2) (gridTiles d o R)) (hK : 0 ≤ K)
    (hc : CompareCore B o R n T K ν)
    (hf : ∀ x ∈ square n, ∃ E, core d o R x ⊆ E ∧ IsFiniteMeasure (ν x) ∧
      NeutralChi (ν x) E C ∧
      K*((∫ v, raw B o R x (principalLift E T v) ∂ν x)+(ν x).real (compass T E)+
        9*(C/(R:ℝ)^2)/(T/2)^2) ≤ p^2500) :
    Control B o R n (gridTiles d o R) (R^2) T p := by
  intro F hF ha
  let f := watch B o R n (gridTiles d o R) (R^2) T
  apply (hc F hF ha f (fun _ he => watch_core B h hT ht (hF he))).trans
  rw [← prod_const (s:=F)]
  apply prod_le_prod₀
  · exact fun i _ => mul_nonneg hK (integral_nonneg fun v => (watch_range B h v).1)
  intro x hx
  obtain ⟨E,he,_,hχ,hb⟩ := hf x (hF hx)
  exact (mul_le_mul_of_nonneg_left (free_cost B h hT ht (hF hx) he hχ) hK).trans hb

end Debye.Cross
