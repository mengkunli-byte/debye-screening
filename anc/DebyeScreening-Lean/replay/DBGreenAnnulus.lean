import DBGreenCut
import DBLogAnnulus

/-! A smooth circle replacement, with an exact match to the logarithm
throughout the transition region of the cutoff once the collars are thin. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.GreenCut
open Radial

variable {x y : Plane} {R a : ℝ} (C : GreenCut x R)

def offset (a R : ℝ) (n : ℕ) := profile a (3*R) (rad n)⁻¹ R + Real.log R

def u (ha : 0 < a) (n : ℕ) : Test :=
  (C.χ.times (ann x ha (3*R) n)).plus (C.χ.scale (-offset a R n))

lemma u_val (ha : 0 < a) (n : ℕ) (y : Plane) :
    (C.u ha n).1 y = C.χ.1 y * ((ann x ha (3*R) n).1 y - offset a R n) := by
  change C.χ.1 y * _ + (-offset a R n) * C.χ.1 y = _
  ring

lemma χ_support : tsupport C.χ.1 ⊆ {y | sep y x ≤ R} := by
  refine closure_minimal ?_ (isClosed_le (sep_cont x) continuous_const)
  intro y hy
  exact le_of_not_gt fun h => hy (C.base y h.le)

lemma u_support (ha : 0 < a) (n : ℕ) : tsupport (C.u ha n).1 ⊆ {y | sep y x ≤ R} := by
  refine closure_minimal ?_ (isClosed_le (sep_cont x) continuous_const)
  intro y hy
  exact le_of_not_gt fun h => hy (by rw [C.u_val,C.base y h.le,zero_mul])

lemma g_support : tsupport C.g.1 ⊆ {y | sep y x ≤ R} := by
  have hm (v : Test) : tsupport (C.χ.times v).1 ⊆ {y | sep y x ≤ R} := by
    refine closure_minimal ?_ (isClosed_le (sep_cont x) continuous_const)
    intro y hy
    exact le_of_not_gt fun h => hy (show C.χ.1 y * v.1 y = 0 by rw [C.base y h.le,zero_mul])
  apply (Test.ts_scale _ _).trans
  apply (Test.ts_plus _ _).trans
  refine union_subset ?_ ((Test.ts_scale _ _).trans (hm _))
  refine (Test.ts_plus _ _).trans (union_subset ?_ ?_)
  · exact (Test.ts_dir _ _).trans ((Test.ts_dir _ _).trans (hm _))
  · exact (Test.ts_dir _ _).trans ((Test.ts_dir _ _).trans (hm _))

lemma matching (ha : 0 < a) (h : a < R/4) {n : ℕ} (hn : (rad n)⁻¹ < R/12)
    (h₁ : R/3 ≤ sep y x) (h₂ : sep y x ≤ 2*R) :
    (ann x ha (3*R) n).1 y - offset a R n = C.L.1 y := by
  have hpos := C.pos
  have hd := inv_pos.mpr (rad_pos n)
  have hc := (slope_smooth ha hd (3*R)).continuous
  have he : (∫ t in sep y x..R, slope a (3*R) (rad n)⁻¹ t) = Real.log R - Real.log (sep y x) := by
    rw [← Real.log_div hpos.ne' (show 0 < sep y x by linarith).ne',
      ← integral_one_div_of_pos (show 0 < sep y x by linarith) hpos]
    apply intervalIntegral.integral_congr
    intro t ht
    have hh := uIcc_subset_Icc (a₂:=R/3) (b₂:=2*R) ⟨h₁,h₂⟩ ⟨by linarith,by linarith⟩ ht
    change gate a (3*R) (rad n)⁻¹ t / t = 1/t
    rw [gate_mid hd (by linarith [hh.1]) (by linarith [hh.2])]
  change profile a (3*R) (rad n)⁻¹ (sep y x) - _ = _
  unfold offset profile
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (sep y x) R) (hc.intervalIntegrable R (3*R)),he,C.ring y h₁ h₂]
  ring

lemma profile_lim (ha : 0 < a) (h : a < R/4) (r : ℝ) (hr : r ≤ R) :
    Tendsto (fun n => profile a (3*R) (rad n)⁻¹ r - offset a R n)
      atTop (𝓝 (-Real.log (max a r))) := by
  have hm (t : ℝ) (ht : t ≤ R) : Tendsto (fun n => profile a (3*R) (rad n)⁻¹ t)
      atTop (𝓝 (Real.log (3*R) - Real.log (max a t))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hh := (fine.const_mul 2).mul_const (1/a)
    rw [mul_zero,zero_mul] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [fine.eventually (gt_mem_nhds (show 0 < R/12 by linarith))] with n hn
    rw [Real.norm_eq_abs]
    exact profile_est ha (inv_pos.mpr (rad_pos n)) (by linarith) (by linarith)
  have ht := (hm r hr).sub ((hm R le_rfl).add_const (Real.log R))
  rw [max_eq_right (show a ≤ R by linarith),sub_add_cancel,sub_right_comm,sub_self,zero_sub] at ht
  exact ht

lemma u_mean (ha : 0 < a) (h : a < R/4) :
    Tendsto (fun n => mean x a (C.u ha n).1) atTop (𝓝 (-Real.log a)) := by
  have hi := profile_lim ha h a (by linarith)
  rw [max_self] at hi
  refine hi.congr (fun n => Eq.symm ?_)
  unfold mean
  apply Real.circleAverage_const_on_circle
  intro z hz
  have hs : sep (z.re,z.im) x = a :=
    (sep_dist _ _).trans ((Metric.mem_sphere.mp hz).trans (abs_of_pos ha))
  rw [C.u_val,C.top _ (by linarith),one_mul]
  change profile a (3*R) (rad n)⁻¹ (sep (z.re,z.im) x) - _ = _
  rw [hs]

lemma pbound (ha : 0 < a) (h : a < R/4) (r : ℝ) (n : ℕ) :
    |profile a (3*R) (rad n)⁻¹ r| ≤ Real.log (3*R/a) := by
  have hd := inv_pos.mpr (rad_pos n)
  by_cases hr : 3*R ≤ r
  · rw [profile_right hd hr,abs_zero]
    exact Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
  have hs : profile a (3*R) (rad n)⁻¹ r = profile a (3*R) (rad n)⁻¹ (max a r) := by
    rcases le_total r a with h'|h'
    · rw [max_eq_left h']; exact profile_left ha hd h'
    · rw [max_eq_right h']
  have he : max a r ≤ 3*R := max_le (by linarith) (le_of_not_ge hr)
  rw [hs,abs_of_nonneg (show 0 ≤ profile a (3*R) (rad n)⁻¹ (max a r) from intervalIntegral.integral_nonneg he (fun x _ => slope_nonneg ha hd (3*R) x))]
  refine (sub_nonneg.mp (profile_behind ha hd (le_max_left _ _) he)).trans ?_
  exact Real.log_le_log (div_pos (by linarith) (lt_max_of_lt_left ha))
    (div_le_div_of_nonneg_left (by linarith) ha (le_max_left _ _))

lemma u_bound (ha : 0 < a) (h : a < R/4) (n : ℕ) (y : Plane) :
    |(C.u ha n).1 y| ≤ |C.χ.1 y| * (2*Real.log (3*R/a) + |Real.log R|) := by
  rw [C.u_val,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sub _ _).trans
  exact (add_le_add (pbound ha h (sep y x) n) ((abs_add_le _ _).trans
    (add_le_add (pbound ha h R n) le_rfl))).trans_eq (by ring)

lemma u_integral (ha : 0 < a) (h : a < R/4) {f : Plane → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ y, (C.u ha n).1 y * f y) atTop (𝓝 (∫ y, C.T a y * f y)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y => ‖C.χ.1 y * f y‖ * (2*Real.log (3*R/a) + |Real.log R|))
  · exact Eventually.of_forall fun n => ((C.u ha n).int_mul f hf).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun y => ?_
    rw [norm_mul,norm_mul,Real.norm_eq_abs ((C.u ha n).1 y),Real.norm_eq_abs (C.χ.1 y),mul_right_comm |C.χ.1 y|]
    exact mul_le_mul_of_nonneg_right (C.u_bound ha h n y) (norm_nonneg _)
  · exact (C.χ.int_mul f hf).norm.mul_const _
  · refine Eventually.of_forall fun y => ?_
    simp only [C.u_val]
    by_cases hy : sep y x ≤ R
    · exact ((profile_lim ha h _ hy).const_mul (C.χ.1 y)).mul_const (f y)
    · simp only [T,C.base y (le_of_not_ge hy),zero_mul]; exact tendsto_const_nhds

end Debye.GreenCut
