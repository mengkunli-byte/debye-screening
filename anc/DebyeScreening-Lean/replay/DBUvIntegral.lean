import DBUvSource
/-! # Integrating an Onsager product over the continuum cells
No continuity in the centre is used; the weight may be merely Borel. -/
open Filter Topology MeasureTheory Real Finset
noncomputable section
namespace Debye.Contour
open Grid Shell Onsager
variable {n k : ℕ} {Q : Square} {ε a d q B u : ℝ}

abbrev cores (Q : Square) (ε : ℝ) (k : ℕ) :=
  Measure.pi (fun _ : Fin k => volume.restrict (Q.core ε))

lemma cores_finite (Q : Square) (ε : ℝ) (k : ℕ) : IsFiniteMeasure (cores Q ε k) := by
  have := Q.core_finite ε
  unfold cores
  infer_instance

lemma core_meas (Q : Square) (ε : ℝ) : MeasurableSet (Q.core ε) :=
  (isOpen_lt (by fun_prop : Continuous (fun x => ‖x-Q.center‖+ε)) continuous_const).measurableSet

lemma ae_cores (Q : Square) (ε : ℝ) (k : ℕ) :
    ∀ᵐ y ∂cores Q ε k, ∀ i, y i ∈ Q.core ε := by
  have := Q.core_finite ε
  apply ae_all_iff.mpr
  exact fun i => (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin k => volume.restrict (Q.core ε)) i).ae (ae_restrict_mem (core_meas Q ε))

def cells (Q : Square) (a : ℝ) (x : Fin k → Site n) :=
    Set.univ.pi (fun i => cell Q.center a (x i))

lemma cells_meas (Q : Square) (a : ℝ) (x : Fin k → Site n) :
    MeasurableSet (cells Q a x) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurable_cell _ _ _)

lemma cells_mass (h : Scale Q ε a n) (x : Fin k → Site n) :
    (cores Q ε k).real (cells Q a x) ≤
      ((2*Q.radius)^2)^k * ∏ i, siteMass (x i) := by
  have := Q.core_finite ε
  simp only [cores,cells,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  rw [show ((2*Q.radius)^2)^k = (∏ _i : Fin k, (2*Q.radius)^2) by simp, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
  intro i _
  have hm := area_site h.apos.le h.span.le (x i)
  have hf := cell_finite Q.center a (x i)
  apply le_trans _ hm
  rw [← cell_area Q.center h.apos.le,Measure.real]
  exact ENNReal.toReal_mono hf.ne (Measure.restrict_le_self _)

lemma integrated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : Scale Q ε a n) (hq : 0 < q) (hq1 : q < 1)
    (hB : 0 ≤ B) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (f : (Fin k → Plane) → E)
    (hf : ∀ y, (∀ i, y i ∈ Q.core ε) → ∀ x : Fin k → Site n,
      (∀ i, y i ∈ cell Q.center a (x i)) →
      ‖f y‖ ≤ B^k * (majorant (walls q) (kernel q) x)^u) :
    ‖∫ y, f y ∂cores Q ε k‖ ≤ coeff ((2*Q.radius)^2*B*(rowCost q+1)^u) u k := by
  have := cores_finite Q ε k
  let C (x : Fin k → Site n) := B^k * (majorant (walls q) (kernel q) x)^u
  have hc (x) : 0 ≤ C x := by
    have := positive_major x q
    unfold C
    positivity
  let g (x : Fin k → Site n) := (cells Q a x).indicator (fun _ => C x)
  have hg (x) (_ : x ∈ univ) : Integrable (g x) (cores Q ε k) :=
    (integrable_const _).indicator (cells_meas _ _ _)
  refine (norm_integral_le_of_norm_le (integrable_finsetSum _ hg) ?_).trans ?_
  · filter_upwards [ae_cores Q ε k] with y hy
    choose x hx using (fun i => cell_cover h (hy i))
    apply (hf y hy x hx).trans
    have hxy : y ∈ cells Q a x := fun i _ => hx i
    have hn (z) (_ : z ∈ univ) : 0 ≤ g z y := Set.indicator_nonneg (fun _ _ => hc z) _
    simpa only [g,Set.indicator_of_mem hxy] using single_le_sum hn (mem_univ x)
  · rw [integral_finsetSum _ hg]
    have ht (x : Fin k → Site n) (_ : x ∈ univ) : (∫ y, g x y ∂cores Q ε k) ≤
        ((2*Q.radius)^2*B)^k * ((∏ i, siteMass (x i)) * (majorant (walls q) (kernel q) x)^u) := by
      unfold g
      rw [integral_indicator_const _ (cells_meas Q a x),smul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (cells_mass h x) (hc x)).trans
      unfold C
      rw [mul_pow]
      exact le_of_eq (by ring)
    apply (sum_le_sum ht).trans
    rw [← mul_sum]
    have hh := (mesh_rows hq.le hq1 h.npos).plain_bound (I:=Fin k) hu hu1
    rw [Fintype.card_fin] at hh
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((2*Q.radius)^2*B)^k)).trans
    simp only [coeff,mul_pow]
    exact le_of_eq (by ring)
end Debye.Contour
