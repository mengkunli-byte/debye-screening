import DBLogMean
import DBLogLinear

/-! Removal of both smooth collars and the far cutoff without an
assumption on the continuum Green function. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Radial

variable {a : ℝ}

def rad (n : ℕ) : ℝ := (n:ℝ)+1

lemma rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

lemma rad_top : Tendsto rad atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

lemma fine : Tendsto (fun n => (rad n)⁻¹) atTop (𝓝 0) := rad_top.inv_tendsto_atTop

lemma enough (a : ℝ) : ∀ᶠ n in atTop, a+(rad n)⁻¹ ≤ rad n - (rad n)⁻¹ := by
  filter_upwards [rad_top.eventually (eventually_ge_atTop (a+2)),fine.eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn hi
  linarith

def logTest (x : Plane) (ha : 0 < a) (n : ℕ) : Test :=
  trial x ha (rad n) (inv_pos.mpr (rad_pos n))

lemma approx_pair (x : Plane) (ha : 0 < a) (v : ℕ → Test)
    {M : ℝ} (hM : ∀ n y θ, |fderiv ℝ (v n).1 y (dir θ)| ≤ M) :
    Tendsto (fun n => pair (logTest x ha n).1 (v n).1 - 2*Real.pi *
      (mean x a (v n).1 - mean x (rad n) (v n).1)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_const_nhds (x:=4*Real.pi*M)).mul fine
  rw [mul_zero] at h
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((enough a).mono fun n hn => pair_error x (v n) ha (inv_pos.mpr (rad_pos n)) hn (hM n)) h

lemma far_constant (x : Plane) (v : Test) :
    ∀ᶠ n in atTop, mean x (rad n) v.1 = 0 := by
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport v.1) from v.2.2).bddAbove_image
    (sep_cont x).continuousOn
  filter_upwards [rad_top.eventually (eventually_gt_atTop R)] with n hn
  unfold mean
  apply Real.circleAverage_const_on_circle
  intro z hz
  have hh : sep (z.re,z.im) x = rad n := (sep_dist _ _).trans
    ((Metric.mem_sphere.mp hz).trans (abs_of_pos (rad_pos n)))
  by_contra he
  exact hn.not_ge (hR ⟨(z.re,z.im),subset_closure he,hh⟩)

lemma pair_weak (x : Plane) (ha : 0 < a) (v : Test) :
    Tendsto (fun n => pair (logTest x ha n).1 v.1) atTop
      (𝓝 (2*Real.pi * mean x a v.1)) := by
  obtain ⟨M,hM⟩ := ray_bound v
  apply tendsto_sub_nhds_zero_iff.mp
  apply (approx_pair x ha (fun _ => v) (M:=M) (fun _ => hM)).congr'
  filter_upwards [far_constant x v] with n hn
  simp [hn]

lemma near_weak (x y : Plane) (ha : 0 < a) :
    Tendsto (fun n => mean x a (logTest y ha n).1 - Real.log (rad n))
      atTop (𝓝 (-circLog a x y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := ((tendsto_const_nhds (x:=(2:ℝ))).mul fine).mul_const (1/a)
  rw [mul_zero,zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [rad_top.eventually (eventually_ge_atTop (a+sep x y)), enough a] with n hn he
  rw [Real.norm_eq_abs,sub_neg_eq_add,sub_add]
  exact mean_inner ha (inv_pos.mpr (rad_pos n)) he x y hn

lemma far_weak (x y : Plane) (ha : 0 < a) :
    Tendsto (fun n => mean x (rad n) (logTest y ha n).1) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_const_nhds (x:=sep x y)).div_atTop
    (tendsto_atTop_add_const_right _ (-sep x y) rad_top)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [rad_top.eventually (eventually_ge_atTop (a+sep x y))] with n hn
  rw [← sub_eq_add_neg]
  exact mean_outer ha (inv_pos.mpr (rad_pos n)) x y hn

lemma pair_cross (x y : Plane) (ha : 0 < a) :
    Tendsto (fun n => pair (logTest x ha n).1 (logTest y ha n).1 -
      2*Real.pi * Real.log (rad n)) atTop (𝓝 (2*Real.pi * -circLog a x y)) := by
  have hp := approx_pair x ha (logTest y ha) (M:=2/a)
    fun n => pot_bound y ha (inv_pos.mpr (rad_pos n)) (rad n)
  have h := hp.add (((near_weak x y ha).sub (far_weak x y ha)).const_mul (2*Real.pi))
  rw [sub_zero,zero_add] at h
  exact h.congr (fun _ => by ring)

end Debye.Radial
