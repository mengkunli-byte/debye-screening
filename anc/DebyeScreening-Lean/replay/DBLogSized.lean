import DBLogPlane

/-! Mixed circle sizes: neutrality is imposed only on the full signed
configuration. Concentric cutoffs are allowed. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Radial
variable {a b δ s : ℝ}

lemma mean_sized (ha : 0 < a) (hs : 0 < s) (hδ : 0 < δ) (hab : a+δ ≤ b-δ)
    (x y : Plane) (hb : s+sep x y ≤ b) :
    |mean x s (pot y a b δ) - (Real.log b - mean x s (safeLog a y))| ≤ 2*δ*(1/a) := by
  rw [← avg_const x s (Real.log b),
    ← avg_sub x hs.le continuous_const (safeLog_cont ha y)]
  apply avg_perturb _ _ _ _ (pot_smooth y ha hδ b).continuous
    (continuous_const.sub (safeLog_cont ha y))
  intro θ
  exact profile_est ha hδ hab (by linarith [sep_tri (pt x s θ) x y,sep_pt x hs θ])

lemma near_sized (x y : Plane) (ha : 0 < a) (hs : 0 < s) :
    Tendsto (fun n => mean x s (logTest y ha n).1 - Real.log (rad n))
      atTop (𝓝 (-mean x s (safeLog a y))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := ((tendsto_const_nhds (x:=(2:ℝ))).mul fine).mul_const (1/a)
  rw [mul_zero,zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [rad_top.eventually (eventually_ge_atTop (s+sep x y)), enough a] with n hn he
  rw [Real.norm_eq_abs,sub_neg_eq_add,sub_add]
  exact mean_sized ha hs (inv_pos.mpr (rad_pos n)) he x y hn

lemma pair_sized (x y : Plane) (hs : 0 < s) (ha : 0 < a) :
    Tendsto (fun n => pair (logTest x hs n).1 (logTest y ha n).1 -
      2*Real.pi * Real.log (rad n)) atTop (𝓝 (2*Real.pi * -mean x s (safeLog a y))) := by
  have hp := approx_pair x hs (logTest y ha) (M:=2/a)
    fun n => pot_bound y ha (inv_pos.mpr (rad_pos n)) (rad n)
  have h := hp.add (((near_sized x y ha hs).sub (far_weak x y ha)).const_mul (2*Real.pi))
  rw [sub_zero,zero_add] at h
  exact h.congr (fun _ => by ring)

lemma concentric (x : Plane) (hs : 0 < s) (a : ℝ) :
    mean x s (safeLog a x) = Real.log (max a s) := by
  unfold mean
  apply Real.circleAverage_const_on_circle
  intro z hz
  rw [Metric.mem_sphere,abs_of_pos hs] at hz
  exact congrArg (fun w => Real.log (max a w)) ((sep_dist (z.re,z.im) x).trans hz)

lemma disjoint_circles {x y : Plane} (hs : 0 < s) (h₁ : 2*s ≤ sep x y)
    (h₂ : s+a ≤ sep x y) : mean x s (safeLog a y) = Real.log (sep x y) := by
  rw [← circLog_eq hs h₁]
  unfold circLog mean
  apply Real.circleAverage_congr_sphere
  intro z hz
  rw [Metric.mem_sphere, abs_of_pos hs] at hz
  have hz' : sep (z.re,z.im) x = s := (sep_dist _ _).trans hz
  have hh := sep_tri x (z.re,z.im) y
  rw [sep_symm x (z.re,z.im),hz'] at hh
  simp only [safeLog]
  rw [max_eq_right (by linarith : a ≤ sep (z.re,z.im) y),
    max_eq_right (by linarith : s ≤ sep (z.re,z.im) y)]

theorem sized_bound {ι : Type} [Fintype ι] (x : ι → Plane) (c r : ι → ℝ)
    (hr : ∀ i,0 < r i) (hz : ∑ i,c i = 0) (u : Test) :
    4*Real.pi*(∑ i,c i * mean (x i) (r i) u.1) - pair u.1 u.1 ≤
      2*Real.pi*(∑ i,c i * ∑ j,c j * -mean (x i) (r i) (safeLog (r j) (x j))) := by
  let F (n : ℕ) := comb (fun i => logTest (x i) (hr i) n) c
  have ht : Tendsto (fun n => pair (F n).1 u.1)
      atTop (𝓝 (2*Real.pi * ∑ i,c i * mean (x i) (r i) u.1)) := by
    simp only [F,pair_comb,mul_sum]
    apply tendsto_finsetSum
    intro i _
    simpa only [mul_left_comm (2*Real.pi) (c i)] using
      ((pair_weak (x i) (hr i) u).const_mul (c i))
  have hu : Tendsto (fun n => pair (F n).1 (F n).1) atTop
      (𝓝 (2*Real.pi*(∑ i,c i * ∑ j,c j * -mean (x i) (r i) (safeLog (r j) (x j))))) := by
    rw [mul_sum]
    simp only [F,pair_comb]
    apply tendsto_finsetSum
    intro i _
    have he (n : ℕ) : pair (logTest (x i) (hr i) n).1 (F n).1 =
        ∑ j, c j * pair (logTest (x i) (hr i) n).1 (logTest (x j) (hr j) n).1 := by
      rw [pair_symm,show F n = _ from rfl]
      unfold F
      rw [pair_comb]
      exact sum_congr rfl fun j _ => congrArg _ (pair_symm _ _)
    have hh := neutral_limit
      (F:=fun j n => pair (logTest (x i) (hr i) n).1 (logTest (x j) (hr j) n).1)
      (L:=fun j => 2*Real.pi * -mean (x i) (r i) (safeLog (r j) (x j)))
      (fun n => 2*Real.pi * Real.log (rad n)) hz
      (fun j => pair_sized (x i) (x j) (hr i) (hr j))
    have hx := hh.const_mul (c i)
    rw [mul_left_comm (2*Real.pi) (c i),mul_sum]
    simp_rw [mul_left_comm (2*Real.pi) (c _)]
    exact hx.congr fun n => congrArg (fun z => c i * z) (he n).symm
  have hv := (ht.const_mul 2).sub (tendsto_const_nhds (x:=pair u.1 u.1))
  rw [←mul_assoc,show (2:ℝ)*(2*Real.pi)=4*Real.pi by ring] at hv
  exact le_of_tendsto_of_tendsto' hv hu (fun n => by
    change 2 * pair (F n).1 u.1 - pair u.1 u.1 ≤ pair (F n).1 (F n).1
    linarith only [pair_sq (F n) u])

end Debye.Radial
