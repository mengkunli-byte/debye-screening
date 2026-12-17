import DBCellCover
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Physical box quadrature. The samples may vary with the mesh,
which also permits the use of finite-difference quotients. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Grid

variable (q : Square)

def pixels (N : ℕ) (u : Heights (order q N)) (x : Plane) : ℝ :=
  ∑ i, (cell q.center (mesh N) i).indicator (fun _ => u i) x

lemma pixels_int (N : ℕ) (u : Heights (order q N)) :
    Integrable (pixels q N u) ∧
    (∫ x,pixels q N u x) = mesh N ^ 2 * ∑ i,u i := by
  have hi (i : Site (order q N)) :
      Integrable ((cell q.center (mesh N) i).indicator (fun _ => u i)) :=
    (integrableOn_const (cell_finite _ _ _).ne).integrable_indicator (measurable_cell ..)
  constructor
  · exact integrable_finsetSum _ (fun i _ => hi i)
  unfold pixels
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_indicator (measurable_cell ..),setIntegral_const,
      cell_area _ (show 0 ≤ mesh N by unfold mesh; positivity),smul_eq_mul]

lemma pixels_eval {N : ℕ} (hn : 0 < N) (u : Heights (order q N)) {x : Plane}
    {i : Site (order q N)} (hi : x ∈ cell q.center (mesh N) i) :
    pixels q N u x = u i := by
  have ha : 0 < mesh N := by unfold mesh; positivity
  rw [pixels,Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hi _
  · intro j _ hj
    exact Set.indicator_of_notMem
      (fun h => Set.disjoint_left.mp (cells_pairwise q.center ha hj) h hi) _
  · simp

lemma pixels_zero {N : ℕ} (u : Heights (order q N)) {x : Plane}
    (hi : ∀ i : Site (order q N), x ∉ cell q.center (mesh N) i) : pixels q N u x = 0 :=
  Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hi i) _

lemma pixels_limit (u : ∀ N, Heights (order q N)) (f : Plane → ℝ)
    (ht : ∀ x ∈ q.inside, ∀ i : ∀ N, Site (order q N),
      Tendsto (fun N => location q.center (mesh N) (i N)) atTop (𝓝 x) →
      Tendsto (fun N => u N (i N)) atTop (𝓝 (f x))) :
    ∀ᵐ x ∂volume,Tendsto (fun N => pixels q N (u N) x) atTop (𝓝 (q.inside.indicator f x)) := by
  have h : ∀ᵐ x ∂volume, ‖x-q.center‖ ≠ q.radius := by
    rw [ae_iff]
    simpa [Metric.sphere,dist_eq_norm] using Measure.addHaar_sphere volume q.center q.radius
  filter_upwards [h] with x hx
  rcases lt_or_gt_of_ne hx with h₁|h₂
  · classical
    have hq : x ∈ q.inside := h₁
    rw [Set.indicator_of_mem hq]
    let i (N : ℕ) : Site (order q N) :=
      if he : ∃ j : Site (order q N), x ∈ cell q.center (mesh N) j then he.choose
      else (⟨0,by simp [order]⟩,⟨0,by simp [order]⟩)
    have hi : ∀ᶠ N in atTop, x ∈ cell q.center (mesh N) (i N) := by
      filter_upwards [inside_cells q hq] with N hn
      simp only [i,dite_eq_left hn]
      exact hn.choose_spec
    have hj := ht x hq i (tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        (hi.mono fun _ hN => (cell_close _ _ hN).le) mesh_zero)
    apply hj.congr'
    filter_upwards [hi,eventually_gt_atTop 0] with N hN hn
    exact (pixels_eval q hn _ hN).symm
  · rw [Set.indicator_of_notMem (show x ∉ q.inside from not_lt.mpr h₂.le)]
    exact tendsto_const_nhds.congr' <| (outside_cells q h₂).mono fun _ h =>
      (pixels_zero q _ h).symm

theorem changing_sum (u : ∀ N, Heights (order q N)) (f : Plane → ℝ)
    {C : ℝ} (hC : ∀ᶠ N in atTop, ∀ i, ‖u N i‖ ≤ C)
    (ht : ∀ x ∈ q.inside, ∀ i : ∀ N, Site (order q N),
      Tendsto (fun N => location q.center (mesh N) (i N)) atTop (𝓝 x) →
      Tendsto (fun N => u N (i N)) atTop (𝓝 (f x))) :
    Tendsto (fun N => mesh N ^ 2 * ∑ i,u N i) atTop (𝓝 (∫ x in q.inside,f x)) := by
  let S := Metric.closedBall q.center (q.radius+1)
  have hs : IsCompact S := isCompact_closedBall _ _
  have he : (fun N => mesh N ^ 2 * ∑ i,u N i) =
      fun N => ∫ x,pixels q N (u N) x := funext fun N => (pixels_int q N _).2.symm
  rw [he, ← integral_indicator (show MeasurableSet q.inside from
    (isOpen_lt (by fun_prop) continuous_const : IsOpen q.inside).measurableSet)]
  refine tendsto_integral_filter_of_dominated_convergence (S.indicator (fun _ => |C|))
    (Eventually.of_forall fun N => (pixels_int q N _).1.aestronglyMeasurable) ?_
    ((integrableOn_const hs.measure_lt_top.ne).integrable_indicator hs.measurableSet)
    (pixels_limit q u f ht)
  filter_upwards [hC,eventually_gt_atTop 0,mesh_zero.eventually (gt_mem_nhds zero_lt_one)] with N hN hn hm
  refine ae_of_all _ fun x => ?_
  by_cases h : ∃ j : Site (order q N), x ∈ cell q.center (mesh N) j
  · obtain ⟨j,hj⟩ := h
    have hx := cell_subset q hn j (a:=x) (by simpa [mesh] using hj)
    change ‖x - q.center‖ < q.radius + 1 / (N:ℝ) at hx
    have hx' : x ∈ S := by
      rw [show S=Metric.closedBall _ _ from rfl, Metric.mem_closedBall,dist_eq_norm]
      rw [one_div] at hx; unfold mesh at hm
      linarith
    rw [pixels_eval q hn _ hj,Set.indicator_of_mem hx']
    exact (hN j).trans (le_abs_self _)
  rw [pixels_zero q _ (not_exists.mp h),norm_zero]
  exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) x

theorem scalar_sum {f : Plane → ℝ} (hf : Continuous f) :
    Tendsto (fun N => mesh N ^ 2 * ∑ i : Site (order q N), f (location q.center (mesh N) i))
      atTop (𝓝 (∫ x in q.inside, f x)) := by
  have hq : IsCompact q.closed := by
    simpa [Square.closed,Metric.closedBall,dist_eq_norm] using isCompact_closedBall q.center q.radius
  obtain ⟨C,hC⟩ := (hq.image hf).isBounded.exists_norm_le
  exact changing_sum q (fun N i => f (location q.center (mesh N) i)) f
    ((eventually_gt_atTop 0).mono fun N hn i => hC _ ⟨_,location_inside q N hn i,rfl⟩)
    (fun x _ _ hi => (hf.tendsto x).comp hi)

end Debye.Grid
