import DBPole
import DBRiemann

/-! # Weighted quadrature of a moving discrete pole
At cells meeting the pole, the vertical displacement in the potential
formula guards the logarithm at one mesh length. This yields an
integrable continuous-space majorant even when the pole moves. -/
open MeasureTheory Filter Topology Real
noncomputable section
namespace Debye.Grid

variable {q : Square} {x y : Plane} {p i : ∀ N, Row q N}

lemma kernelAt_limit (hp : tracks q x p)
    (hi : Tendsto (fun N => loc q N (i N)) atTop (𝓝 y)) (hy : 0 < sep y x) :
    Tendsto (fun N => kernelAt (mesh N) (p N) (i N)) atTop (𝓝 (-log (sep y x))) := by
  have ha : ∀ᶠ N in atTop, 0 < mesh N := (eventually_gt_atTop 0).mono
    (fun N hn => by unfold mesh; positivity)
  have h := Pot.scaling (x := fun N => dx (p N) (i N)) (y := fun N => dy (p N) (i N))
    mesh_zero ha (u:=y.1-x.1) (v:=y.2-x.2)
    (by simp only [dx_mul q.center]; exact hi.fst_nhds.sub hp.approach.fst_nhds)
    (by simp only [dy_mul q.center]; exact hi.snd_nhds.sub hp.approach.snd_nhds) (sqrt_pos.mp hy)
  rw [sep,log_sqrt (by positivity)]
  exact h.neg

end Debye.Grid

namespace Debye.GreenCut
open Grid Radial

variable {q : Square} {x y : Plane} {R : ℝ} {p : ∀ N, Row q N}
variable (C : GreenCut x R)

private lemma Td_point (hp : tracks q x p) {f : Plane → ℝ} (hf : Continuous f)
    (hy : 0 < sep y x) (i : ∀ N, Row q N)
    (hi : Tendsto (fun N => loc q N (i N)) atTop (𝓝 y)) :
    Tendsto (fun N => C.Td q N (p N) (i N) * f (loc q N (i N))) atTop (𝓝 (C.T 0 y * f y)) := by
  rw [T, max_eq_right hy.le]
  exact ((C.χ.diff.continuous.continuousAt.tendsto.comp hi).mul
    (kernelAt_limit hp hi hy)).mul (hf.continuousAt.tendsto.comp hi)

private lemma Td_ae (hp : tracks q x p) {f : Plane → ℝ} (hf : Continuous f) :
    ∀ᵐ y ∂volume, Tendsto
      (fun N => pixels q N (fun j => C.Td q N (p N) j * f (loc q N j)) y)
      atTop (𝓝 (q.inside.indicator (fun t => C.T 0 t * f t) y)) := by
  have h : ∀ᵐ y ∂volume, ‖y-q.center‖ ≠ q.radius := by
    rw [ae_iff]
    simpa [Metric.sphere,dist_eq_norm] using Measure.addHaar_sphere volume q.center q.radius
  filter_upwards [h, off_center x] with y hy he
  rcases lt_or_gt_of_ne hy with h₁|h₂
  · classical
    have hq : y ∈ q.inside := h₁
    rw [Set.indicator_of_mem hq]
    let i (N : ℕ) : Row q N :=
      if he : ∃ j : Row q N, y ∈ cell q.center (mesh N) j then he.choose
      else (⟨0,by simp [order]⟩,⟨0,by simp [order]⟩)
    have hi : tracks q y i := by
      filter_upwards [inside_cells q hq] with N hn
      simp only [i,dite_eq_left hn]
      exact hn.choose_spec
    apply (C.Td_point hp hf he i hi.approach).congr'
    filter_upwards [hi,eventually_gt_atTop 0] with N hN hn
    exact (pixels_eval q hn (fun j => C.Td q N (p N) j * f (loc q N j)) hN).symm
  · rw [Set.indicator_of_notMem (show y ∉ q.inside from not_lt.mpr h₂.le)]
    exact tendsto_const_nhds.congr' <| (outside_cells q h₂).mono fun _ h =>
      (pixels_zero q _ h).symm

private lemma pole_distance {a : ℝ} (ha : 0 < a) (u v : Plane) :
    let r := √((a+|u.2-v.2|)^2+(u.1-v.1)^2)
    a ≤ r ∧ sep u v ≤ r ∧ r ≤ sep u v + a := by
  intro r
  have h₀ := sqrt_nonneg ((a+|u.2-v.2|)^2+(u.1-v.1)^2)
  have hs := Real.sq_sqrt (show 0 ≤ (a+|u.2-v.2|)^2+(u.1-v.1)^2 by positivity)
  have ht := (dist_nonneg (x:=u) (y:=v)).trans (sep_ge u v)
  have hm : |u.2-v.2| ≤ sep u v := by
    exact (show |u.2-v.2| ≤ dist u v by simp [Prod.dist_eq,Real.dist_eq]).trans (sep_ge u v)
  have hh : (sep u v)^2 = (u.1-v.1)^2+(u.2-v.2)^2 := sq_sqrt (by positivity)
  change 0 ≤ r at h₀
  change r^2 = _ at hs
  have hn := mul_nonneg ha.le (abs_nonneg (u.2-v.2))
  refine ⟨?_,?_,?_⟩
  · nlinarith only [ha,h₀,hs,hn,sq_nonneg (u.1-v.1),sq_nonneg |u.2-v.2|]
  · nlinarith only [h₀,ht,hs,hh,hn,sq_abs (u.2-v.2),sq_nonneg a]
  · nlinarith only [h₀,ht,ha,hs,hh,mul_le_mul_of_nonneg_left hm ha.le,sq_abs (u.2-v.2)]

private def price (R : ℝ) : ℝ :=
  |log (R+3)| + |log (R/2)| + |log 5| + |∫ t in Set.Ioi (0:ℝ), Pot.major t|

private lemma Td_bound {N : ℕ} {i j : Row q N} (ha : 0 < mesh N) (hb : mesh N ≤ 1)
    (hx : dist (loc q N i) x < mesh N) (hy : dist (loc q N j) y < mesh N)
    (ht : sep (loc q N j) x < R) (he : 0 < sep y x) :
    ‖C.Td q N i j‖ ≤ price R + ‖C.T 0 y‖ := by
  let u := loc q N j
  let v := loc q N i
  have hz : sep y u ≤ 2 * mesh N := by
    rw [sep_symm]; exact (sep_bound u y).trans (by linarith)
  have hw : sep v x ≤ 2 * mesh N := (sep_bound _ _).trans (by linarith)
  let r := √((mesh N+|u.2-v.2|)^2+(u.1-v.1)^2)
  obtain ⟨ha',hr,hr'⟩ := pole_distance ha u v
  have h₁ : sep y x ≤ r * 5 := by linarith [sep_tri y u x,sep_tri u v x]
  have h₂ : r ≤ R+3 := by
    have := sep_tri u x v
    rw [sep_symm x v] at this
    linarith
  have hrp : 0 < r := ha.trans_le ha'
  have hlow : -(|log (R/2)| + ‖C.T 0 y‖) ≤ log (sep y x) := by
    rcases le_total (sep y x) (R/2) with h|h
    · rw [T,C.top y h,one_mul,norm_neg,Real.norm_eq_abs,max_eq_right he.le]
      linarith [neg_abs_le (log (sep y x)),abs_nonneg (log (R/2))]
    · linarith [log_le_log (show 0 < R/2 by linarith [C.pos]) h,
        neg_abs_le (log (R/2)),norm_nonneg (C.T 0 y)]
  have hlog : |log r| ≤ |log (R+3)| + |log (R/2)| + |log 5| + ‖C.T 0 y‖ := by
    have hu := log_le_log he h₁
    rw [log_mul hrp.ne' (by norm_num)] at hu
    exact abs_le.mpr ⟨by linarith [abs_nonneg (log (R+3)),le_abs_self (log 5)],
      by linarith [log_le_log hrp h₂,le_abs_self (log (R+3)),abs_nonneg (log (R/2)),
        abs_nonneg (log 5),norm_nonneg (C.T 0 y)]⟩
  change ‖C.χ.1 u * (-Pot.physical (mesh N) (dx i j) (dy i j))‖ ≤ _
  rw [norm_mul,norm_neg,Real.norm_eq_abs,abs_of_nonneg (C.range u).1]
  refine (mul_le_of_le_one_left (norm_nonneg _) (C.range u).2).trans ?_
  rw [Real.norm_eq_abs,Pot.physical_split _ _ ha,dx_mul q.center,dy_mul q.center,
    ← log_sqrt (by positivity)]
  refine (abs_sub _ _).trans ?_
  exact (add_le_add hlog ((Pot.error_bound _ _).trans (le_abs_self _))).trans
    (le_of_eq (by unfold price; ring))

theorem Td_integral (hx : x ∈ q.core R) (hp : tracks q x p)
    {f : Plane → ℝ} (hf : Continuous f) :
    Tendsto (fun N => mesh N ^ 2 * ∑ i, C.Td q N (p N) i * f (loc q N i))
      atTop (𝓝 (∫ y, C.T 0 y * f y)) := by
  let u (N : ℕ) (j : Row q N) := C.Td q N (p N) j * f (loc q N j)
  have he : (fun N => mesh N ^ 2 * ∑ i, C.Td q N (p N) i * f (loc q N i)) =
      fun N => ∫ y, pixels q N (u N) y := funext fun N => (pixels_int q N _).2.symm
  have ha : (∫ y, C.T 0 y * f y) =
      ∫ y, q.inside.indicator (fun t => C.T 0 t * f t) y := by
    rw [integral_indicator (show MeasurableSet q.inside from
      (isOpen_lt (by fun_prop) continuous_const : IsOpen q.inside).measurableSet)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have h : R ≤ sep y x := le_of_not_ge (fun h => hy (support_ball hx h))
    rw [T,C.base _ h,zero_mul,zero_mul]
  rw [he,ha]
  obtain ⟨A,hA⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hf.continuousOn
  let S := Metric.closedBall x (R+1)
  have hs : IsCompact S := isCompact_closedBall _ _
  have hc : Integrable (C.T 0) := by
    simpa using C.T_integrable (continuous_const (y:=(1:ℝ)))
  have hj : Integrable (S.indicator (fun _ => price R)) :=
    (integrableOn_const hs.measure_lt_top.ne).integrable_indicator hs.measurableSet
  have hz : 0 ≤ price R := by unfold price; positivity
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun N => (pixels_int q N (u N)).1.aestronglyMeasurable) ?_
    ((hj.add hc.norm).mul_const |A|) (C.Td_ae hp hf)
  filter_upwards [hp,eventually_gt_atTop 0,mesh_zero.eventually (gt_mem_nhds zero_lt_one)]
    with N hN hn hm
  filter_upwards [off_center x] with y hy
  change ‖pixels q N (u N) y‖ ≤ (S.indicator (fun _ => price R) y + ‖C.T 0 y‖) * |A|
  have hz' : 0 ≤ S.indicator (fun _ => price R) y :=
    Set.indicator_nonneg (fun _ _ => hz) _
  by_cases h : ∃ j : Row q N, y ∈ cell q.center (mesh N) j
  · obtain ⟨j,hj⟩ := h
    rw [pixels_eval q hn (u N) hj]
    by_cases ht : sep (loc q N j) x < R
    · have hy' : dist (loc q N j) y < mesh N := cell_close _ _ hj
      have hs' : y ∈ S := by
        rw [show S = Metric.closedBall _ _ from rfl,Metric.mem_closedBall]
        have hv := dist_triangle y (loc q N j) x
        rw [dist_comm y (loc q N j)] at hv
        linarith [sep_ge (loc q N j) x]
      rw [Set.indicator_of_mem hs']
      exact (norm_mul_le _ _).trans (mul_le_mul
        (C.Td_bound (by unfold mesh; positivity) hm.le (cell_close _ _ hN) hy' ht hy)
        ((hA _ (Metric.mem_closedBall.mpr ((sep_ge _ _).trans ht.le))).trans (le_abs_self A))
        (norm_nonneg _) (by positivity))
    · change ‖C.χ.1 (loc q N j) * kernelAt (mesh N) (p N) j * f _‖ ≤ _
      rw [C.base _ (le_of_not_gt ht),zero_mul,zero_mul,norm_zero]
      positivity
  · rw [pixels_zero q (u N) (not_exists.mp h),norm_zero]
    positivity

end Debye.GreenCut
