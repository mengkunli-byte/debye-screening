import DBOnBridge
import DBTiltJoint
/-! # Uniform exponential estimates for discrete Dirichlet vertices

The radius is fixed before removing the mesh. Neither an asymptotic
for the Green function nor a limit of partition functions is required. -/
open Filter Topology MeasureTheory Real Finset
noncomputable section
namespace Debye.Grid
open Onsager

lemma order_pos (Q : Square) (N : ℕ) : 0 < order Q N := by unfold order; omega

lemma mesh_len (Q:Square) {N:ℕ} (hN:0<N) :
    Q.radius ≤ (order Q N:ℝ)*mesh N ∧ (order Q N:ℝ)*mesh N ≤ 2*Q.radius+1 := by
  have hp:=Q.pos
  have hN': (1:ℝ)≤N:=by exact_mod_cast hN
  have hn : 0<(N:ℝ) := by positivity
  rw [mesh,← div_eq_mul_inv, le_div_iff₀ hn, div_le_iff₀ hn]; unfold order; push_cast
  have hh := Nat.floor_le (show 0 ≤ Q.radius*N by positivity)
  have hl := Nat.lt_floor_add_one (Q.radius*(N:ℝ))
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) ⌊Q.radius*(N:ℝ)⌋₊]

lemma area_site {a A : ℝ} {n : ℕ} (ha : 0 ≤ a) (hh : (n:ℝ)*a ≤ A) :
    ∀i:Site n, a^2 ≤ A^2 * siteMass i := by
  intro i
  have hn : 0 < (n:ℝ) := by exact_mod_cast Fin.pos i.1
  rw [siteMass, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← mul_pow, mul_comm a]
  exact pow_le_pow_left₀ (by positivity) hh 2

theorem dirichlet_bare_uniform (Q:Square) (bK:ℝ) {d:ℝ} (hd:0<d) (hd1:d<1) :
    UniformVertexExp (dirichlet d 0 bK Q) atTop := by
  have : ∀ N, IsProbabilityMeasure (dirichlet d 0 bK Q N) := dirichlet_prob hd _ _ _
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
  have := (real_law (order Q N) d 0 0 .D hd le_rfl (Or.inl rfl)).2.1
  unfold dirichlet; rw [show act d 0 bK (mesh N) = 0 by simp [act]]
  have ha:0<mesh N:=by unfold mesh; positivity
  exact moments_bound (mesh_rows hq0.le hq1 (order_pos Q N)) ha (area_site ha.le (mesh_len Q hN).2) hl (sq_nonneg _) hh (div_nonneg hd.le hq0.le) ((div_lt_one hq0).mpr hq).le (Shell.bare_D Q.center bK hd hq0 ha Q.pos (mesh_len Q hN).1) w hL

end Debye.Grid

namespace Debye
variable {d bK : ℝ}

theorem activate_D (hd : 0 < d) (hd1 : d < 1)
    (h : ∀ q, ∃ μ Z, FiniteLaw d 0 .D q μ Z ∧ HasVertexExp μ ∧
      Grid.MixedLimit atTop (Grid.dirichlet d 0 bK q) μ) (z : ℝ) :
    ∃ ν, ∃ Z : Square → ℝ, MeshD d z bK ν ∧
      ∀ q, FiniteLaw d z .D q (ν q) (Z q) ∧ HasVertexExp (ν q) ∧
      Grid.MixedLimit atTop (Grid.dirichlet d z bK q) (ν q) ∧
      UniformVertexExp (Grid.dirichlet d z bK q) atTop ∧
      JointAlong atTop (Grid.dirichlet d z bK q) (ν q) .D ∧
      Tendsto (fun N => ∫ a, Real.exp (perturbVertex z (collar q).window a)
        ∂Grid.dirichlet d 0 bK q N) atTop (𝓝 (Z q)) := by
  apply activate_D_all hd _ z
  intro q
  obtain ⟨μ,Z,hμ,he,hlim⟩ := h q
  exact ⟨μ,Z,hμ,he,hlim,Grid.dirichlet_bare_uniform q bK hd hd1⟩

end Debye
