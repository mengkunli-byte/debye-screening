import DBPole

/-! Uniform convergence of the subtracted lattice Green kernel on every
closed annulus. In particular it holds across the cutoff's transition bonds. -/
open MeasureTheory Finset Filter Topology Real
noncomputable section
namespace Debye.GreenCut
open Grid Radial
variable {q : Square} {x : Plane} {R : ℝ} {p : ∀ N, Row q N}
variable (C : GreenCut x R)

lemma touch_small (hp : tracks q x p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ i, Touch (C.χd q N) i →
      |kernelAt (mesh N) (p N) i - C.Ld q N i| ≤ ε := by
  by_contra hf
  have hs := (not_eventually.mp hf).and_eventually
    ((eventually_gt_atTop 0).and (mesh_zero.eventually
      (gt_mem_nhds (show 0 < R/12 by linarith [C.pos]))))
  simp only [frequently_atTop,not_forall,not_le] at hs
  choose m hm hi using hs
  choose i ht he using fun j => (hi j).1
  have hr (j : ℕ) := C.χd_touch (hi j).2.2
    (by have := (hi j).2.1; unfold mesh; positivity) (ht j)
  let y (j : ℕ) := loc q (m j) (i j)
  have hc : ∀ j, y j ∈ Metric.closedBall x (2*R) :=
    fun j => Metric.mem_closedBall.mpr ((sep_ge _ _).trans (hr j).2)
  obtain ⟨z,_,φ,hφ,hz⟩ := (isCompact_closedBall x (2*R)).tendsto_subseq hc
  have hzm : R/3 ≤ sep z x :=
    ge_of_tendsto ((sep_cont x).continuousAt.tendsto.comp hz)
      (Eventually.of_forall fun j => (hr (φ j)).1)
  have hzp : 0 < (z.1-x.1)^2+(z.2-x.2)^2 := by
    apply Real.sqrt_pos.mp
    change 0 < sep z x
    linarith [C.pos]
  have hzM : sep z x ≤ 2*R :=
    le_of_tendsto ((sep_cont x).continuousAt.tendsto.comp hz)
      (Eventually.of_forall fun j => (hr (φ j)).2)
  have hm' : Tendsto (m ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hm tendsto_id).comp hφ.tendsto_atTop
  have hk := hp.approach.comp hm'
  let X (j : ℕ) := dx (p (m (φ j))) (i (φ j))
  let Y (j : ℕ) := dy (p (m (φ j))) (i (φ j))
  have hX : Tendsto (fun j => mesh (m (φ j)) * (X j:ℝ)) atTop (𝓝 (z.1-x.1)) := by
    exact ((continuous_fst.continuousAt.tendsto.comp hz).sub (continuous_fst.continuousAt.tendsto.comp hk)).congr' (Eventually.of_forall fun j =>
      (dx_mul q.center _ _ _).symm)
  have hY : Tendsto (fun j => mesh (m (φ j)) * (Y j:ℝ)) atTop (𝓝 (z.2-x.2)) := by
    exact ((continuous_snd.continuousAt.tendsto.comp hz).sub (continuous_snd.continuousAt.tendsto.comp hk)).congr' (Eventually.of_forall fun j =>
      (dy_mul q.center _ _ _).symm)
  have hP := (Pot.scaling (x:=X) (y:=Y) (mesh_zero.comp hm')
    (Eventually.of_forall fun j => by change 0 < mesh (m (φ j))
                                      have := (hi (φ j)).2.1
                                      unfold mesh; positivity) hX hY hzp).neg
  have hL := C.L.diff.continuous.continuousAt.tendsto.comp hz
  rw [C.ring _ hzm hzM,sep, Real.log_sqrt (by positivity)] at hL
  have h := (hP.sub hL).abs
  rw [sub_self,abs_zero] at h
  obtain ⟨j,hj⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact (he (φ j)).not_ge hj.le

end Debye.GreenCut
