import DBLogPlane
import DBLaplacian

/-! Local logarithmic annuli: zero trace and the weak energy pairing
against an arbitrary smooth test. Independent of the choice of wall. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Radial

variable {x y : Plane} {a b r : ℝ} {q : Square} {w : Wall}

def ann (x : Plane) (ha : 0 < a) (b : ℝ) (n : ℕ) : Test :=
  trial x ha b (inv_pos.mpr (rad_pos n))

theorem ann_support (ha : 0 < a) (h : x ∈ q.core b) (n : ℕ) :
    tsupport (ann x ha b n).1 ⊆ q.inside := by
  refine (trial_support _ _ _ _).trans ?_
  intro y hy
  change ‖y - q.center‖ < q.radius
  change ‖x - q.center‖ + b < q.radius at h
  rw [← dist_eq_norm] at h ⊢
  linarith only [Metric.mem_closedBall.mp hy, dist_triangle y x q.center,h]

lemma ann_in (x : Plane) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun n => mean x a (ann x ha b n).1) atTop (𝓝 (Real.log b - Real.log a)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (fine.const_mul 2).mul_const (1/a)
  rw [mul_zero,zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [fine.eventually (gt_mem_nhds (show 0 < (b-a)/2 by linarith))] with n hn
  have ht := mean_inner ha (inv_pos.mpr (rad_pos n)) (b:=b) (by linarith) x x
    (by simpa [sep] using hab.le)
  rw [circLog_self ha,← Real.norm_eq_abs] at ht
  exact ht

lemma ann_out (ha : 0 < a) (hr : 0 < r) (h : b + r ≤ sep x y) (n : ℕ) :
    mean y r (ann x ha b n).1 = 0 := by
  unfold mean
  apply Real.circleAverage_const_on_circle
  intro z hz
  have hs : sep (z.re,z.im) y = r :=
    (sep_dist _ _).trans ((Metric.mem_sphere.mp hz).trans (abs_of_pos hr))
  have hi := sep_tri x (z.re,z.im) y
  rw [sep_symm x (z.re,z.im),hs] at hi
  exact profile_right (inv_pos.mpr (rad_pos n)) (by linarith)

lemma ann_at (x : Plane) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    mean x b (ann x ha b n).1 = 0 := by
  unfold mean
  apply Real.circleAverage_const_on_circle
  intro z hz
  have hs : sep (z.re,z.im) x = b :=
    (sep_dist _ _).trans ((Metric.mem_sphere.mp hz).trans (abs_of_pos hb))
  exact profile_right (inv_pos.mpr (rad_pos n)) hs.symm.le

lemma ann_err (x : Plane) (ha : 0 < a) (hab : a < b) (v : ℕ → Test)
    {M : ℝ} (hm : ∀ n y θ, |fderiv ℝ (v n).1 y (dir θ)| ≤ M) :
    Tendsto (fun n => pair (ann x ha b n).1 (v n).1 - 2*Real.pi *
      (mean x a (v n).1 - mean x b (v n).1)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := fine.const_mul (4*Real.pi*M)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [fine.eventually (gt_mem_nhds (show 0 < (b-a)/2 by linarith))] with n hn
  exact pair_error x (v n) ha (inv_pos.mpr (rad_pos n)) (by linarith) (hm n)

lemma ann_weak (x : Plane) (ha : 0 < a) (hab : a < b) (v : Test) :
    Tendsto (fun n => pair (ann x ha b n).1 v.1) atTop
      (𝓝 (2*Real.pi * (mean x a v.1 - mean x b v.1))) := by
  obtain ⟨M,hM⟩ := ray_bound v
  exact tendsto_sub_nhds_zero_iff.mp (ann_err x ha hab (fun _ => v) (M:=M) (fun _ => hM))

lemma ann_self (x : Plane) (ha : 0 < a) (hab : a < b) :
    Tendsto (fun n => pair (ann x ha b n).1 (ann x ha b n).1) atTop
      (𝓝 (2*Real.pi * (Real.log b - Real.log a))) := by
  have h := ann_err x ha hab (ann x ha b) (M:=2/a)
    (fun n => pot_bound x ha (inv_pos.mpr (rad_pos n)) b)
  simp only [ann_at x ha (ha.trans hab),sub_zero] at h
  simpa only [sub_add_cancel,zero_add] using h.add ((ann_in x ha hab).const_mul (2*Real.pi))

def transTest (v u : Test) (t : ℝ) : Test := v.plus (u.scale t)

lemma trans_allowed {v u : Test} (hv : allowed w q v) (hu : tsupport u.1 ⊆ q.inside)
    (t : ℝ) : allowed w q (transTest v u t) :=
  fun hw => (v.ts_plus (u.scale t)).trans <| union_subset (hv hw) ((u.ts_scale t).trans hu)

lemma trans_mean (v u : Test) (t : ℝ) (x : Plane) (hr : 0 < r) :
    mean x r (transTest v u t).1 = mean x r v.1 + t * mean x r u.1 := by
  have h : Continuous (fun z : ℂ => (z.re,z.im)) := by fun_prop
  have ht : Continuous (fun z : ℂ => t * u.1 (z.re,z.im)) :=
    continuous_const.mul (u.2.1.continuous.comp h)
  exact (Real.circleAverage_fun_add ((v.2.1.continuous.comp h).continuousOn.circleIntegrable hr.le)
    (ht.continuousOn.circleIntegrable hr.le)).trans (congrArg (_ + ·)
      (Real.circleAverage_fun_smul (𝕜:=ℝ) (E:=ℝ) (a:=t)
        (f:=fun z : ℂ => u.1 (z.re,z.im))))

lemma trans_deriv (v u : Test) (t : ℝ) (y z : Plane) :
    fderiv ℝ (transTest v u t).1 y z = fderiv ℝ v.1 y z + t * fderiv ℝ u.1 y z := by
  have hd := u.2.1.differentiable (by simp) y
  change fderiv ℝ (fun x => v.1 x + t*u.1 x) y z = _
  rw [fderiv_fun_add (v.2.1.differentiable (by simp) y) (hd.const_mul t),fderiv_const_mul hd]
  rfl

lemma trans_energy (v u : Test) (S : Set Plane) (hu : tsupport u.1 ⊆ S)
    (t d : ℝ) : energy d S (transTest v u t) =
      energy d S v + stiffness d * (2*t*pair u.1 v.1 + t^2*pair u.1 u.1) := by
  have he (g : Test) : energy d S g = stiffness d * ∫ y in S, dot g.1 g.1 y := by
    simp [energy,dot,pow_two]
  have hf : dot (transTest v u t).1 (transTest v u t).1 =
      fun y => dot v.1 v.1 y + (2*t * dot u.1 v.1 y + t^2 * dot u.1 u.1 y) := by
    funext y
    simp only [dot,trans_deriv]
    ring
  have hi (g : Test) : (∫ y in S, dot u.1 g.1 y) = pair u.1 g.1 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y h
    simp [dot,fderiv_of_notMem_tsupport ℝ (fun hh => h (hu hh))]
  rw [he,he,hf]
  simp only
  have hd : IntegrableOn (fun y => 2*t * dot u.1 v.1 y + t^2 * dot u.1 u.1 y) S :=
    (((dot_int u v).integrableOn.const_mul _).add ((dot_int u u).integrableOn.const_mul _))
  rw [integral_add (dot_int v v).integrableOn hd,
    integral_add ((dot_int u v).integrableOn.const_mul _) ((dot_int u u).integrableOn.const_mul _),
    integral_const_mul,integral_const_mul,hi,hi,mul_add]

end Debye.Radial
