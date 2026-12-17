import DBNeumann
import DBUvSource
open Filter Topology MeasureTheory Real Finset
noncomputable section
namespace Debye.Grid
open Onsager

theorem neumann_bare_uniform (Q:Square) (bK:ℝ) {d:ℝ} (hd:0<d) (hd1:d<1) :
    UniformVertexExp (neumann d 0 bK Q) atTop := by
  have : ∀ N, IsProbabilityMeasure (neumann d 0 bK Q N) := neumann_prob hd _ _ _
  apply Onsager.exponential
  intro w
  obtain ⟨q,hq,hq1⟩:= exists_between hd1
  have hq0:= hd.trans hq
  obtain ⟨L,hL⟩:=w.bdd
  have hl:0≤L:=le_trans (norm_nonneg _) (hL 0)
  let H:=exp (bK/2)*Shell.baseCost d Q.radius (Shell.margin d)
  have hh:0≤H:=by have:=Q.pos; unfold H Shell.baseCost; positivity
  refine ⟨L*(2*Q.radius+1)^2*H*(rowCost q+1)^(d/q), d/q, by have:=rowCost_pos hq1;positivity, (div_lt_one hq0).2 hq, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have := quotientBare_prob (seed Q N) hd
  unfold neumann; rw [show act d 0 bK (mesh N) = 0 by simp [act],freeLaw_zero _ hd]
  have ha:0<mesh N:=by unfold mesh; positivity
  exact moments_bound (ρ:=quotientBare (seed Q N) d) (mesh_rows hq0.le hq1 (order_pos Q N)) ha (area_site ha.le (mesh_len Q hN).2) hl (sq_nonneg _) hh (div_nonneg hd.le hq0.le) ((div_lt_one hq0).mpr hq).le (Shell.bare_N (seed Q N) Q.center bK hd hq0 ha Q.pos (mesh_len Q hN).1) w hL

end Debye.Grid
