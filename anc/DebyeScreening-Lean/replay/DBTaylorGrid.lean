import DBWallCost

/-! A uniform consistency proof for the lattice Laplacian. Apply the
mean-value theorem to a first difference, then to the derivative.
No third derivative estimates or unproved big-O constants are needed. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Grid

lemma secant2 (f : Test) (x v : Plane) {h : ℝ} (hh : 0 < h) :
    ∃ t : ℝ, |t| < h ∧ f.1 (x+h • v)-2*f.1 x+f.1 (x-h • v) =
      h^2 * ((f.dir v).dir v).1 (x+t • v) := by
  let y := x-h • v
  have hc (z : Plane) : Continuous (fun t : ℝ => f.1 (z + t • v)) :=
    f.2.1.continuous.comp (by fun_prop)
  have hd (z : Plane) (t : ℝ) :
      HasDerivAt (fun t : ℝ => f.1 (z+t • v)) ((f.dir v).1 (z+t • v)) t := by
    have hs : HasDerivAt (fun t : ℝ => z+t • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add z
    exact (f.diff _).hasFDerivAt.comp_hasDerivAt _ hs
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope
    (fun t => f.1 (x+t • v)-f.1 (y+t • v))
    (fun t => (f.dir v).1 (x+t • v)-(f.dir v).1 (y+t • v))
    hh ((hc x).sub (hc y)).continuousOn (fun t _ => (hd x t).sub (hd y t))
  obtain ⟨c,hc,hc'⟩ := fd_rep (f.dir v) v hh (y+a • v)
  have hy : y+h • v=x := sub_add_cancel _ _
  have hz : y+a • v+h • v=x+a • v := by rw [add_right_comm,hy]
  have hp : y+a • v+c • v=x+((a+c)-h) • v := by
    rw [sub_smul,add_smul]
    unfold y
    abel
  refine ⟨a+c-h,abs_lt.mpr ⟨by linarith [ha.1,hc.1],by linarith [ha.2,hc.2]⟩,?_⟩
  simp only [hy,zero_smul,add_zero,sub_zero] at he
  rw [fd,hz,he,hp] at hc'
  rw [← hc']
  change f.1 (x+h • v)-2*f.1 x+f.1 y = _
  field_simp
  ring

lemma axis_error (f : Test) {v : Plane} (hv : ‖v‖=1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ x : Plane,
    |2*f.1 x-f.1 (x+mesh N • v)-f.1 (x-mesh N • v)
      + mesh N ^ 2 * ((f.dir v).dir v).1 x| ≤ mesh N ^ 2 * ε := by
  let g := (f.dir v).dir v
  obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuous_iff.mp
    (g.2.2.uniformContinuous_of_continuous g.2.1.continuous) ε hε
  filter_upwards [eventually_gt_atTop 0,mesh_zero.eventually (gt_mem_nhds hδ)] with N hN hδ' x
  obtain ⟨t,ht,he⟩ := secant2 f x v (show 0 < mesh N by unfold mesh; positivity)
  have hn : dist x (x+t • v) < δ := by
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_eq_abs]
    exact ht.trans hδ'
  have h := hc hn
  rw [Real.dist_eq] at h
  have hh : 2*f.1 x-f.1 (x+mesh N • v)-f.1 (x-mesh N • v) + mesh N ^ 2 * g.1 x =
      mesh N ^ 2 * (g.1 x-g.1 (x+t • v)) := by
    rw [mul_sub,← he]
    ring
  rw [hh,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left h.le (sq_nonneg _)

theorem four_point (f : Test) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ x : Plane,
    |(4*f.1 x - f.1 (x+(mesh N,0)) - f.1 (x-(mesh N,0)) -
      f.1 (x+(0,mesh N)) - f.1 (x-(0,mesh N))) - (-(mesh N)^2*f.lap.1 x)| ≤ (mesh N)^2*ε := by
  have h₁ : ‖Test.e₁‖ = 1 := by simp [Test.e₁,Prod.norm_def]
  have h₂ : ‖Test.e₂‖ = 1 := by simp [Test.e₂,Prod.norm_def]
  filter_upwards [axis_error f h₁ (ε/2) (by positivity),
    axis_error f h₂ (ε/2) (by positivity)] with N h k x
  specialize h x
  specialize k x
  rw [show mesh N • Test.e₁ = (mesh N,0) by simp [Test.e₁,Prod.smul_mk]] at h
  rw [show mesh N • Test.e₂ = (0,mesh N) by simp [Test.e₂,Prod.smul_mk]] at k
  rw [abs_le] at h k ⊢
  unfold Test.lap Test.plus
  dsimp only
  constructor <;> linarith

theorem wall_neighbourhood {q : Square} {f : Test} (hf : tsupport f.1 ⊆ q.inside) :
    ∀ᶠ N in atTop, ∀ i : Site (order q N), groundedEnds i ≠ 0 →
      f.1 (location q.center (mesh N) i) = 0 ∧
      ∀ y, ‖y-location q.center (mesh N) i‖ ≤ 2*mesh N → f.1 y = 0 := by
  obtain ⟨C,hC,h⟩ := margin hf
  filter_upwards [eventually_gt_atTop 0,
    mesh_zero.eventually (gt_mem_nhds (show 0 < (q.radius-C)/3 by linarith))]
      with N hN hn i hi
  have hb (y : Plane) (hy : ‖y-location q.center (mesh N) i‖ ≤ 2*mesh N) :
      f.1 y = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hm := norm_sub_le_norm_sub_add_norm_sub (location q.center (mesh N) i) y q.center
    rw [norm_sub_rev (location q.center (mesh N) i) y] at hm
    linarith [h _ ht,wall_far hN i hi]
  exact ⟨hb _ (by rw [sub_self,norm_zero]; unfold mesh; positivity),hb⟩

end Debye.Grid
#print axioms Debye.Grid.four_point
#print axioms Debye.Grid.wall_neighbourhood
