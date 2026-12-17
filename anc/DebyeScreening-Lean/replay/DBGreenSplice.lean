import DBGreenAnnulus

/-! Integration by parts for a smooth splice to the logarithmic annulus. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.GreenCut
open Radial

variable {x y : Plane} {R a : ℝ} (C : GreenCut x R)

lemma d_times (f v : Test) (e y : Plane) :
    ((f.times v).dir e).1 y = f.1 y * (v.dir e).1 y + v.1 y * (f.dir e).1 y := by
  change fderiv ℝ (fun z => f.1 z * v.1 z) y e = _
  rw [fderiv_fun_mul (f.diff y) (v.diff y)]
  rfl

lemma u_dir (ha : 0 < a) (n : ℕ) (e y : Plane) :
    ((C.u ha n).dir e).1 y = C.χ.1 y * ((ann x ha (3*R) n).dir e).1 y +
      ((ann x ha (3*R) n).1 y - offset a R n) * (C.χ.dir e).1 y := by
  rw [u,Test.dir_sum,d_times,Test.dir_scale]
  ring

lemma d_cases (ha : 0 < a) (h : a < R/4) {n : ℕ} (hn : (rad n)⁻¹ < R/12)
    (e y : Plane) :
    (C.χ.dir e).1 y = 0 ∨
    ((ann x ha (3*R) n).1 y - offset a R n = C.L.1 y ∧
    ((ann x ha (3*R) n).dir e).1 y = (C.L.dir e).1 y) := by
  by_cases h₁ : sep y x < R/2
  · left
    have he : C.χ.1 =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [(sep_cont x).continuousAt.eventually (gt_mem_nhds h₁)] with z hz
      exact C.top z hz.le
    change fderiv ℝ C.χ.1 y e = 0
    rw [he.fderiv_eq,fderiv_const_apply]
    rfl
  by_cases h₂ : R < sep y x
  · left
    have he : C.χ.1 =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(sep_cont x).continuousAt.eventually (lt_mem_nhds h₂)] with z hz
      exact C.base z hz.le
    change fderiv ℝ C.χ.1 y e = 0
    rw [he.fderiv_eq,fderiv_const_apply]
    rfl
  right
  have hpos := C.pos
  have he : (fun z => (ann x ha (3*R) n).1 z - offset a R n) =ᶠ[𝓝 y] C.L.1 := by
    filter_upwards [(sep_cont x).continuousAt.eventually
      (lt_mem_nhds (show R/3 < sep y x by linarith)),(sep_cont x).continuousAt.eventually
      (gt_mem_nhds (show sep y x < 2*R by linarith))] with z h₃ h₄
    exact C.matching ha h hn h₃.le h₄.le
  refine ⟨he.eq_of_nhds,?_⟩
  change fderiv ℝ (ann x ha (3*R) n).1 y e = fderiv ℝ C.L.1 y e
  rw [← he.fderiv_eq,fderiv_fun_sub ((ann x ha (3*R) n).diff y) (differentiableAt_const _),fderiv_const_apply,sub_zero]

lemma dot_coords (f v : Test) (y : Plane) :
    dot f.1 v.1 y = (f.dir Test.e₁).1 y * (v.dir Test.e₁).1 y +
      (f.dir Test.e₂).1 y * (v.dir Test.e₂).1 y := rfl

lemma parts_lap (f v : Test) : pair f.1 v.1 = -(∫ y, f.lap.1 y * v.1 y) := by
  unfold pair
  simp only [dot_coords]
  change _ = -(∫ y, (((f.dir Test.e₁).dir Test.e₁).1 y +
    ((f.dir Test.e₂).dir Test.e₂).1 y) * v.1 y)
  simp only [add_mul]
  rw [integral_add (Test.int_mul _ _ (Test.diff _).continuous)
    (Test.int_mul _ _ (Test.diff _).continuous),
    integral_add (Test.int_mul _ _ (Test.diff _).continuous)
    (Test.int_mul _ _ (Test.diff _).continuous),
    Test.by_parts (f.dir Test.e₁) v,Test.by_parts (f.dir Test.e₂) v,neg_add]

lemma g_pair (v : Test) : pair (C.χ.times C.L).1 v.1 - pair C.L.1 (C.χ.times v).1 =
    -(2*Real.pi) * (∫ y, C.g.1 y * v.1 y) := by
  have hi (f t : Test) : Integrable (fun y => -(f.1 y * t.1 y)) := (f.int_mul _ t.diff.continuous).neg
  rw [parts_lap,parts_lap,← integral_neg,← integral_neg,← integral_const_mul,
    ← integral_sub (hi _ _) (hi _ _)]
  apply integral_congr_ae
  filter_upwards with y
  change -(_ * v.1 y) - -(C.L.lap.1 y * (C.χ.1 y * v.1 y)) =
    _ * ((2 * Real.pi)⁻¹ * ((C.χ.times C.L).lap.1 y + -1 * (C.χ.1 y * C.L.lap.1 y)) * v.1 y)
  field_simp
  ring

lemma u_comm (ha : 0 < a) (h : a < R/4) {n : ℕ} (hn : (rad n)⁻¹ < R/12) (v : Test) :
    pair (C.u ha n).1 v.1 = pair (ann x ha (3*R) n).1 (C.χ.times v).1 +
      -(2*Real.pi) * (∫ y, C.g.1 y * v.1 y) := by
  rw [← C.g_pair]
  have hi (f v w z : Test) : Integrable (fun y => dot f.1 v.1 y - dot w.1 z.1 y) :=
    (dot_int _ _).sub (dot_int _ _)
  unfold pair
  rw [← integral_sub (dot_int _ _) (dot_int _ _),
    ← integral_add (dot_int _ _) (hi _ _ _ _)]
  apply integral_congr_ae
  filter_upwards with y
  have he (e : Plane) :
      ((C.u ha n).dir e).1 y * (v.dir e).1 y =
      ((ann x ha (3*R) n).dir e).1 y * ((C.χ.times v).dir e).1 y +
      (((C.χ.times C.L).dir e).1 y * (v.dir e).1 y -
        (C.L.dir e).1 y * ((C.χ.times v).dir e).1 y) := by
    rw [C.u_dir,d_times,d_times]
    rcases C.d_cases ha h hn e y with hh | ⟨hh,he⟩
    · rw [hh]; ring
    · rw [hh,he]; ring
  simp only [dot_coords,he Test.e₁,he Test.e₂]
  ring

lemma χ_means (ha : 0 < a) (h : a < R/4) :
    mean x a C.χ.1 = 1 ∧ mean x (3*R) C.χ.1 = 0 := by
  have hpos := C.pos
  unfold mean
  constructor
  · apply Real.circleAverage_const_on_circle
    intro z hz
    have hs : sep (z.re,z.im) x = a :=
      (sep_dist _ _).trans ((Metric.mem_sphere.mp hz).trans (abs_of_pos ha))
    exact C.top _ (by linarith)
  · apply Real.circleAverage_const_on_circle
    intro z hz
    have hs : sep (z.re,z.im) x = 3*R :=
      (sep_dist _ _).trans ((Metric.mem_sphere.mp hz).trans (abs_of_pos (by linarith)))
    exact C.base _ (by linarith)

lemma χ_mul_means (ha : 0 < a) (h : a < R/4) (v : Test) :
    mean x a (C.χ.times v).1 = mean x a v.1 ∧ mean x (3*R) (C.χ.times v).1 = 0 := by
  have hpos := C.pos
  unfold mean
  constructor
  · apply Real.circleAverage_congr_sphere
    intro z hz
    have hs : sep (z.re,z.im) x = a :=
      (sep_dist _ _).trans ((Metric.mem_sphere.mp hz).trans (abs_of_pos ha))
    exact show C.χ.1 _ * v.1 _ = _ by rw [C.top _ (by linarith),one_mul]
  · apply Real.circleAverage_const_on_circle
    intro z hz
    have hs : sep (z.re,z.im) x = 3*R :=
      (sep_dist _ _).trans ((Metric.mem_sphere.mp hz).trans (abs_of_pos (by linarith)))
    exact show C.χ.1 _ * v.1 _ = 0 by rw [C.base _ (by linarith),zero_mul]

theorem u_weak (ha : 0 < a) (h : a < R/4) (v : Test) :
    Tendsto (fun n => (2*Real.pi)⁻¹ * pair (C.u ha n).1 v.1) atTop
      (𝓝 (mean x a v.1 - ∫ y, C.g.1 y * v.1 y)) := by
  have hi := ann_weak x ha (show a < 3*R by linarith) (C.χ.times v)
  rw [(C.χ_mul_means ha h _).1,(C.χ_mul_means ha h _).2,sub_zero] at hi
  have hj := ((hi.add_const (-(2*Real.pi) * (∫ y, C.g.1 y * v.1 y))).const_mul ((2*Real.pi)⁻¹))
  convert hj.congr' (f₂:=fun n => (2*Real.pi)⁻¹ * pair (C.u ha n).1 v.1) ?_ using 2
  · field_simp; ring
  · filter_upwards [fine.eventually (gt_mem_nhds (show 0 < R/12 by linarith))] with n hn
    rw [C.u_comm ha h hn]

lemma lap_zero (v : Test) : (∫ y, v.lap.1 y) = 0 := by
  change (∫ y, ((v.dir Test.e₁).dir Test.e₁).1 y + ((v.dir Test.e₂).dir Test.e₂).1 y) = 0
  rw [integral_add (Test.integrable _) (Test.integrable _)]
  have h₁ := (v.dir Test.e₁).dir_neutral Test.e₁
  have h₂ := (v.dir Test.e₂).dir_neutral Test.e₂
  unfold neutral at h₁ h₂
  rw [h₁,h₂,add_zero]

theorem g_integral : (∫ y, C.g.1 y) = 1 := by
  have hpos := C.pos
  have ha : 0 < R/8 := by linarith
  have h : R/8 < R/4 := by linarith
  have hi := ann_weak x ha (show R/8 < 3*R by linarith) C.χ
  rw [(C.χ_means ha h).1,(C.χ_means ha h).2,sub_zero,mul_one] at hi
  have hp : pair C.L.1 C.χ.1 = 2*Real.pi := by
    refine tendsto_nhds_unique (f:=fun n => pair (ann x ha (3*R) n).1 C.χ.1)
      (tendsto_const_nhds.congr' ?_) hi
    filter_upwards [fine.eventually (gt_mem_nhds (show 0 < R/12 by linarith))] with n hn
    apply integral_congr_ae
    filter_upwards with y
    have he (e : Plane) : (C.L.dir e).1 y * (C.χ.dir e).1 y =
        ((ann x ha (3*R) n).dir e).1 y * (C.χ.dir e).1 y := by
      rcases C.d_cases ha h hn e y with hh | ⟨_,he⟩
      · rw [hh,mul_zero,mul_zero]
      · rw [he]
    exact congrArg₂ (·+·) (he Test.e₁) (he Test.e₂)
  rw [parts_lap] at hp
  change (∫ y, (2*Real.pi)⁻¹ * ((C.χ.times C.L).lap.1 y + (-1) * (C.χ.1 y * C.L.lap.1 y))) = 1
  have hj : Integrable (fun y => -1 * (C.χ.1 y * C.L.lap.1 y)) :=
    (C.χ.int_mul _ C.L.lap.diff.continuous).const_mul _
  rw [integral_const_mul,integral_add (Test.integrable _) hj,lap_zero,zero_add,
    integral_const_mul,neg_one_mul,show (fun y => C.χ.1 y * C.L.lap.1 y) =
      (fun y => C.L.lap.1 y * C.χ.1 y) from funext fun y => mul_comm _ _,hp]
  exact inv_mul_cancel₀ (by positivity)

end Debye.GreenCut
