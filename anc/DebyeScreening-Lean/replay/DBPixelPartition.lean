import DBPixelLp
import DBRiemann
import DBPole
import DBPlasmaConfig
import DBUvProd

/-! Exact tensor-pixel quadrature for bounded Borel complex weights,
including the empty-product case. No sample values of a weight are used. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Grid
open Plasma Contour
variable {q : Square} {k N : ℕ} {r : ℝ}

def slab (q : Square) (N : ℕ) (j : Fin k → Row q N) : Set (Fin k → Plane) :=
  Set.univ.pi (fun i => cell q.center (mesh N) (j i))

lemma slab_meas (q : Square) (N : ℕ) (j : Fin k → Row q N) :
    MeasurableSet (slab q N j) := MeasurableSet.univ_pi (fun _ => measurable_cell ..)

lemma slab_finite (q : Square) (N : ℕ) (j : Fin k → Row q N) :
    volume (slab q N j) ≠ ⊤ := by
  rw [slab,volume_pi_pi]
  exact ENNReal.prod_ne_top (fun _ _ => (cell_finite _ _ _).ne)

lemma slab_area (q : Square) (N : ℕ) (j : Fin k → Row q N) :
    volume.real (slab q N j) = (mesh N ^ 2)^k := by
  rw [Measure.real_def,slab,volume_pi_pi,ENNReal.toReal_prod]
  have hh (i) := cell_area q.center (show 0 ≤ mesh N by unfold mesh; positivity) (j i)
  simp only [Measure.real_def] at hh
  simp only [hh,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

def liftMesh (q : Square) (N : ℕ) (U : (Fin k → Row q N) → ℂ) (y : Fin k → Plane) : ℂ :=
  ∑ j, (slab q N j).indicator (fun _ => U j) y

lemma lift_meas (q : Square) (N : ℕ) (U : (Fin k → Row q N) → ℂ) :
    Measurable (liftMesh q N U) :=
  Finset.measurable_sum _ (fun _ _ => measurable_const.indicator (slab_meas ..))

lemma lift_eval (q : Square) (hn : 0 < N) (U : (Fin k → Row q N) → ℂ) {y : Fin k → Plane}
    {j : Fin k → Row q N} (hj : y ∈ slab q N j) : liftMesh q N U y = U j := by
  have ha : 0 < mesh N := by unfold mesh; positivity
  rw [liftMesh,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · exact Set.indicator_of_mem hj _
  · intro l _ hl
    apply Set.indicator_of_notMem
    intro h
    exact hl (funext fun i => by
      by_contra hh
      exact Set.disjoint_left.mp (cells_pairwise q.center ha hh)
        (h i (Set.mem_univ _)) (hj i (Set.mem_univ _)))

lemma lift_outside (q : Square) (N : ℕ) (U : (Fin k → Row q N) → ℂ) {y : Fin k → Plane}
    (hj : ∀ j, y ∉ slab q N j) : liftMesh q N U y = 0 :=
  Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hj j) _

lemma lift_power (q : Square) (hn : 0 < N) (U : (Fin k → Row q N) → ℂ) (hr : 1 < r) :
    Integrable (fun y => ‖liftMesh q N U y‖ ^ r) ∧
    (∫ y, ‖liftMesh q N U y‖ ^ r) = (mesh N ^ 2)^k * ∑ j, ‖U j‖ ^ r := by
  have h : (fun y => ‖liftMesh q N U y‖ ^ r) =
      fun y => ∑ j, (slab q N j).indicator (fun _ => ‖U j‖ ^ r) y := by
    funext y
    by_cases he : ∃ j, y ∈ slab q N j
    · obtain ⟨j,hj⟩ := he
      rw [lift_eval q hn U hj,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · symm; exact Set.indicator_of_mem hj _
      · intro l _ hl
        apply Set.indicator_of_notMem
        intro h
        exact hl (funext fun i => by
          by_contra hh
          exact Set.disjoint_left.mp
            (cells_pairwise q.center (show 0 < mesh N by unfold mesh; positivity) hh)
            (h i (Set.mem_univ _)) (hj i (Set.mem_univ _)))
    · rw [lift_outside q N U (not_exists.mp he),norm_zero,
        Real.zero_rpow (zero_lt_one.trans hr).ne']
      symm; exact Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (not_exists.mp he j) _
  rw [h]
  have hi (j) : Integrable ((slab q N j).indicator (fun _ => ‖U j‖ ^ r)) :=
    (integrableOn_const (slab_finite q N j)).integrable_indicator (slab_meas ..)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_indicator (slab_meas ..),setIntegral_const,slab_area,smul_eq_mul]

lemma lift_weight (q : Square) (N : ℕ) (U : (Fin k → Row q N) → ℂ)
    (s : Fin k → Bool) (w : Fin k → Weight) :
    (∫ y, markedWeight s w y * liftMesh q N U y) =
      ∑ j, (∏ i, signed (∫ x in cell q.center (mesh N) (j i), w i x) (s i)) * U j := by
  obtain ⟨L,hL⟩ := markedWeight.bdd s w
  have h (j : Fin k → Row q N) :
      Integrable ((slab q N j).indicator (fun y => markedWeight s w y * U j)) := by
    apply IntegrableOn.integrable_indicator _ (slab_meas ..)
    refine (integrableOn_const (C:=L*‖U j‖) (slab_finite q N j)).mono'
      ((markedWeight.measurable s w).mul measurable_const).aestronglyMeasurable
      (ae_of_all _ (fun y => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _)
  simp only [liftMesh,Finset.mul_sum,← Set.indicator_mul_right]
  rw [integral_finsetSum _ (fun j _ => h j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator (slab_meas ..),integral_mul_const,slab,volume_pi,
    Measure.restrict_pi_pi]
  unfold markedWeight
  let g (i : Fin k) (y : Plane) := signed (w i y) (s i)
  rw [integral_fintype_prod_eq_prod g]
  simp only [g,signed_int]

lemma slab_in (q : Square) (hn : 0 < N) (hm : mesh N < 1)
    (j : Fin k → Row q N) : slab q N j ⊆ dom q (-1) k := by
  intro y hy i hi
  have hx := cell_subset q hn (j i) (a:=y i) (by simpa [mesh] using hy i hi)
  change ‖y i - q.center‖ < q.radius + 1 / (N:ℝ) at hx
  change ‖y i - q.center‖ + -1 < q.radius
  rw [one_div] at hx
  unfold mesh at hm
  linarith

lemma lift_supp (q : Square) (hn : 0 < N) (hm : mesh N < 1)
    (U : (Fin k → Row q N) → ℂ) {y : Fin k → Plane} (hy : y ∉ dom q (-1) k) :
    liftMesh q N U y = 0 :=
  lift_outside q N U (fun j hj => hy (slab_in q hn hm j hj))

end Debye.Grid
