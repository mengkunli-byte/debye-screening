import DBGridChi
import DBSusceptibility

/-! # A box-independent upper Riemann bound on real smears

Even without an exhaustion rate the square cells are disjoint and the
point sample error is paid inside a single fixed compact neighbourhood
of the support of the test. No assertion on point sampling Borel weights. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye

lemma Test.integrable_sq (f : Test) : Integrable (fun x => (f.1 x)^2) := by
  simp only [sq]
  exact (f.2.1.continuous.mul f.2.1.continuous).integrable_of_hasCompactSupport
    (f.2.2.mul_right (f' := f.1)) (μ := volume)

namespace Grid
variable {n : ℕ} {a : ℝ}

private lemma strip_unique {i j : Fin n} {x o : ℝ} (ha : 0 < a)
    (hi : x ∈ Set.Ico (o + ((i.val:ℝ)+1/2-n/2)*a-a/2)
      (o + ((i.val:ℝ)+1/2-n/2)*a+a/2))
    (hj : x ∈ Set.Ico (o + ((j.val:ℝ)+1/2-n/2)*a-a/2)
      (o + ((j.val:ℝ)+1/2-n/2)*a+a/2)) : i = j := by
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have hz : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    linarith [hi.2,hj.1,mul_le_mul_of_nonneg_right hz ha.le]
  · have hz : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    linarith [hj.2,hi.1,mul_le_mul_of_nonneg_right hz ha.le]

lemma cells_pairwise (o : Plane) (ha : 0 < a) :
    Pairwise (Function.onFun Disjoint (cell (n:=n) o a)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij <| Prod.ext
    (strip_unique (o:=o.1) ha hi.1 hj.1) (strip_unique (o:=o.2) ha hi.2 hj.2)

lemma cell_close (o : Plane) (i : Site n) {x : Plane}
    (hx : x ∈ cell o a i) : dist (location o a i) x < a := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,abs_lt]
  constructor <;> constructor <;> linarith [hx.1.1,hx.1.2,hx.2.1,hx.2.2]

lemma center_sum (f : Test) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℝ), 0 < a → a < δ → ∀ (n : ℕ) (o : Plane),
      a^2 * ∑ i : Site n, (f.1 (location o a i))^2 ≤ f.mass + ε := by
  let K : Set Plane := (fun p : Plane × Plane => p.1 + p.2) ''
    (tsupport f.1 ×ˢ Metric.closedBall 0 1)
  have hk : IsCompact K := (f.2.2.prod (isCompact_closedBall 0 1)).image (by fun_prop)
  let s := ε / (volume.real K + 1)
  have hs : 0 < s := by unfold s; positivity
  have hf : Continuous (fun x => (f.1 x)^2) := f.2.1.continuous.pow 2
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hf.continuousOn) s hs
  refine ⟨min 1 δ,by positivity,fun a ha ha' n o => ?_⟩
  let g (x : Plane) := (f.1 x)^2 + K.indicator (fun _ => s) x
  have hg : Integrable g := f.integrable_sq.add
    ((integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet)
  have hn (x : Plane) : 0 ≤ g x :=
    add_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => hs.le) x)
  refine le_trans (b := ∫ x in ⋃ i : Site n, cell o a i, g x) ?_ ?_
  · rw [integral_iUnion_fintype (measurable_cell o a) (cells_pairwise o ha)
      (fun _ => hg.integrableOn), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← cell_area o ha.le i, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (cell_finite o a i).ne)
      hg.integrableOn (measurable_cell _ _ _) ?_
    intro x hx
    by_cases hy : f.1 (location o a i) = 0
    · simpa [hy] using hn x
    have hxy := cell_close o i hx
    have hkh : location o a i ∈ K := ⟨(location o a i,0),
      ⟨subset_tsupport _ hy,Metric.mem_closedBall_self (by norm_num)⟩,add_zero _⟩
    have hkx : x ∈ K := by
      refine ⟨(location o a i,x-location o a i),⟨subset_tsupport _ hy,?_⟩,by simp⟩
      rw [Metric.mem_closedBall,dist_zero_right,← dist_eq_norm,dist_comm]
      exact (hxy.trans (lt_min_iff.mp ha').1).le
    have hh := hu _ hkh _ hkx (hxy.trans (lt_min_iff.mp ha').2)
    rw [Real.dist_eq] at hh
    dsimp [g]
    rw [Set.indicator_of_mem hkx]
    linarith [(abs_lt.mp hh).2]
  · apply le_trans (setIntegral_le_integral hg (Eventually.of_forall hn))
    unfold g
    rw [integral_add f.integrable_sq
      ((integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet),
      integral_indicator_const s hk.measurableSet,smul_eq_mul]
    apply add_le_add le_rfl
    unfold s
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith

end Grid
end Debye

namespace Debye.Grid

lemma mesh_zero : Tendsto mesh atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem GridChi.field {d z bK C : ℝ} (hd : 0 < d) (hc : 0 < C)
    (h : GridChi d z bK C) : MeshField d z bK C := by
  intro f ε hε
  obtain ⟨δ,hδ,he⟩ := center_sum f (ε/C) (div_pos hε hc)
  filter_upwards [h] with q hq
  filter_upwards [hq, mesh_zero.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0]
    with N hN ht hpos
  have hp : 0 < (N:ℝ) := by positivity
  have ha : 0 < mesh N := inv_pos.mpr hp
  let u (i : Site (order q N)) := f.1 (location q.center (mesh N) i)
  have hm := (sample_measurable (n:=order q N) q.center (mesh N) d bK).aemeasurable
    (μ := (box (order q N) d (act d z bK (mesh N)) 0 .D).law)
  have hr := ((measurable_eval f).pow_const 2).aestronglyMeasurable
    (μ := dirichlet d z bK q N)
  have hi := grid_integrable hd z bK q N u
  change AEStronglyMeasurable (fun a : Sample => (a.1 f)^2) (dirichlet d z bK q N) at hr
  unfold dirichlet at hr ⊢
  rw [integrable_map_measure hr hm, integral_map hm hr]
  change Integrable (fun x : Heights (order q N) => (mesh N ^ 2 * ∑ i, x i * u i)^2) _ ∧
    (∫ x : Heights (order q N), (mesh N ^ 2 * ∑ i, x i * u i)^2 ∂_) ≤ _
  simp only [mul_pow,integral_const_mul]
  refine ⟨hi.const_mul _, (mul_le_mul_of_nonneg_left (hN u) (sq_nonneg _)).trans ?_⟩
  calc
    _ = C * ((mesh N)^2 * ∑ i, u i ^ 2) := by unfold mesh; field_simp
    _ ≤ C * (f.mass + ε/C) := mul_le_mul_of_nonneg_left (he _ ha ht _ _) hc.le
    _ = _ := by rw [mul_add,mul_div_cancel₀ ε hc.ne']

end Debye.Grid
