import DBGreenSplice

/-! Energy of the regularized circle splice. The common outer energy is
independent of the circle radius and contains only the fixed cutoff. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.GreenCut
open Radial

variable {x y : Plane} {R a : ℝ} (C : GreenCut x R)

lemma u_ray (ha : 0 < a) (h : a < R/4) :
    ∃ K : ℝ, ∀ n y θ, |fderiv ℝ (C.χ.times (C.u ha n)).1 y (dir θ)| ≤ K := by
  obtain ⟨M,hM⟩ := ray_bound C.χ
  let H := 2*Real.log (3*R/a) + |Real.log R|
  refine ⟨2/a + 2*H*M,fun n y θ => ?_⟩
  have hχ : |C.χ.1 y| ≤ 1 := by rw [abs_of_nonneg (C.range y).1]; exact (C.range y).2
  have hb : |((ann x ha (3*R) n).dir (dir θ)).1 y| ≤ 2/a :=
    pot_bound x ha (inv_pos.mpr (rad_pos n)) _ y θ
  have hB : |(ann x ha (3*R) n).1 y - offset a R n| ≤ H :=
    (abs_sub _ _).trans <| (add_le_add (pbound ha h (sep y x) n) ((abs_add_le _ _).trans
      (add_le_add (pbound ha h R n) le_rfl))).trans_eq (by unfold H; ring)
  have ht : |(C.χ.dir (dir θ)).1 y| ≤ M := hM y θ
  change |((C.χ.times (C.u ha n)).dir (dir θ)).1 y| ≤ _
  rw [d_times,C.u_dir,C.u_val]
  have ha' : 0 ≤ H := (abs_nonneg _).trans hB
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right hχ (abs_nonneg _))
    (mul_le_mul (mul_le_mul hχ hB (abs_nonneg _) zero_le_one) ht (abs_nonneg _)
      (mul_nonneg zero_le_one ha'))).trans ?_
  rw [one_mul,one_mul]
  refine (add_le_add ((abs_add_le _ _).trans ?_) le_rfl).trans_eq
    (show 2/a + H*M + H*M = _ by ring)
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right hχ (abs_nonneg _)).trans (by simpa using hb))
    (mul_le_mul hB ht (abs_nonneg _) ha')

lemma E_int : Integrable (fun y => (C.L.1 y)^2 *
    (((C.χ.dir Test.e₁).1 y)^2 + ((C.χ.dir Test.e₂).1 y)^2)) := by
  have h := C.L.diff.continuous
  have hi := (C.χ.dir Test.e₁).diff.continuous
  have hj := (C.χ.dir Test.e₂).diff.continuous
  simp only [pow_two]
  exact ((h.mul h).mul ((hi.mul hi).add (hj.mul hj))).integrable_of_hasCompactSupport
    (C.L.2.2.mul_right.mul_right)

lemma u_comm_energy (ha : 0 < a) (h : a < R/4) {n : ℕ} (hn : (rad n)⁻¹ < R/12) :
    pair (C.u ha n).1 (C.u ha n).1 =
    pair (ann x ha (3*R) n).1 (C.χ.times (C.u ha n)).1 + (2*Real.pi)*C.E := by
  unfold pair E
  rw [mul_inv_cancel_left₀ (by positivity : (2*Real.pi) ≠ 0),
    ← integral_add (dot_int _ _) C.E_int]
  apply integral_congr_ae
  filter_upwards with y
  have he (e : Plane) :
      ((C.u ha n).dir e).1 y * ((C.u ha n).dir e).1 y =
      ((ann x ha (3*R) n).dir e).1 y * ((C.χ.times (C.u ha n)).dir e).1 y +
      (C.L.1 y)^2 * ((C.χ.dir e).1 y)^2 := by
    rw [d_times,C.u_dir,C.u_val]
    rcases C.d_cases ha h hn e y with hh | ⟨hh,_⟩
    · rw [hh]; ring
    · rw [hh]; ring
  simp only [dot_coords,he Test.e₁,he Test.e₂]
  ring

theorem u_energy (ha : 0 < a) (h : a < R/4) :
    Tendsto (fun n => (2*Real.pi)⁻¹ * pair (C.u ha n).1 (C.u ha n).1) atTop
      (𝓝 (-Real.log a + C.E)) := by
  obtain ⟨K,hK⟩ := C.u_ray ha h
  have hh := ann_err x ha (show a < 3*R by linarith) (fun n => C.χ.times (C.u ha n))
    (M:=K) hK
  simp only [(fun v => (C.χ_mul_means ha h v).1),(fun v => (C.χ_mul_means ha h v).2),sub_zero] at hh
  have hi := hh.add ((C.u_mean ha h).const_mul (2*Real.pi))
  simp only [sub_add_cancel,zero_add] at hi
  have hj := (hi.add_const (2*Real.pi * C.E)).const_mul ((2*Real.pi)⁻¹)
  convert hj.congr' (f₂:=fun n => (2*Real.pi)⁻¹ * pair (C.u ha n).1 (C.u ha n).1) ?_ using 2
  · field_simp
  · filter_upwards [fine.eventually (gt_mem_nhds (show 0 < R/12 by linarith))] with n hn
    rw [C.u_comm_energy ha h hn]

end Debye.GreenCut

#print axioms Debye.GreenCut.u_weak
#print axioms Debye.GreenCut.u_energy
#print axioms Debye.GreenCut.g_integral
