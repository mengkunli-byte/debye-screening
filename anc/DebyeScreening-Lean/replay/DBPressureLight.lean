import DBPressureTail
/-! Absolute continuity of local expectations; no hypotheses at the
corners or on the regularity of the external Borel weights. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye.Press.Atlas
open Marks Grid Onsager Contour Energy
variable {d ε : ℝ} (A : Atlas d)

lemma light_sq (q : Square) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Weight, Positive w → (∀ x, (w x).re ≤ 2) →
      (∫ a, ‖a.2 w‖^2 ∂A.M 0 .D q) ≤ ε + C*(∫ x in q.inside,(w x).re) := by
  obtain ⟨Ω,mΩ,μ,X,V,hg,hv,eq⟩ := Angular.expose (A.bare .D q)
  obtain ⟨t,ht,ht1⟩ := exists_between A.hd1
  let p := t / d
  have hd := A.hd
  have hp : 1 < p := (one_lt_div hd).mpr ht
  have hq : d*p ≤ t := (mul_div_cancel₀ t hd.ne').le
  let B := coeff (uvCost d t p q) (d/t*p) 2
  have hl : Tendsto (fun x : ℝ => 4*x^(1-p)*B) atTop (𝓝 0) := by
    simpa only [neg_sub,mul_zero,zero_mul] using
      ((tendsto_rpow_neg_atTop (show 0 < p-1 by linarith)).const_mul 4).mul_const B
  obtain ⟨R,hR,hB⟩ := ((eventually_gt_atTop (0:ℝ)).and (hl.eventually (gt_mem_nhds he))).exists
  have hq' := q.pos
  refine ⟨R*((edge q)^2*2),by unfold edge; positivity,fun w hw hu => ?_⟩
  rw [eq,←show 2*1 = 2 from rfl,←moment_identity]
  refine le_of_tendsto (hg.mixed_cut_all hv (hg.cut_uniform hd A.hd1)
    (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 (diagonalSign 1) (fun _=>w)).norm ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hq')] with a ha hr
  simp only [Grid.charMixed,probeMix,univ_eq_empty,sum_empty,phase_zero,one_mul]
  refine (trunc_sq hg ha hp hR hw hu).trans ?_
  rw [add_comm ε]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (hg.kernel_Lp hd ha (le_of_lt hr) (diagonalSign 1) (by linarith : 0 < p) hq ht1)
    (by positivity)).trans (le_of_lt hB))

lemma young {x y t : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y ≤ t*x^2 + t⁻¹*y^2 := by
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,←mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne']
  nlinarith [sq_nonneg (t*x-y),mul_nonneg (mul_nonneg ht.le hx) hy]

theorem light (q : Square) (z : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Weight, Positive w → (∀ x, (w x).re ≤ 2) →
      first (A.M z .D q) w ≤ ε + C*(∫ x in q.inside,(w x).re) := by
  have := A.prob 0 .D q
  have hz := A.zpos z .D q
  have hz' := A.zpos (2*z) .D q
  let t := ε * A.Z z .D q / (2 * A.Z (2*z) .D q)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨C,hC,h⟩ := A.light_sq q (show 0 < t * ε * A.Z z .D q / 2 by positivity)
  refine ⟨t⁻¹ * C / A.Z z .D q,by positivity,fun w hw hu => ?_⟩
  have hi := (A.has 0 .D q).moment (diagonalSign 1) (fun _=>w)
  have hI : Integrable (fun a : Sample => ‖a.2 w‖^2) (A.M 0 .D q) := by
    simpa only [Onsager.diagonal,Complex.norm_real,Real.norm_eq_abs,mul_one,
      abs_of_nonneg (sq_nonneg (_:ℝ))] using hi.norm
  have hJ := (A.has 0 .D q).int_exp (2*z) q.window
  rw [first,(A.tilt z .D q).2,integral_tilted]
  simp only [smul_eq_mul,div_mul_eq_mul_div,integral_div]
  change (∫ a,Real.exp (perturbVertex z q.window a)*single w a ∂A.M 0 .D q) /
    zfun (A.M 0 .D q) z q.window ≤ _
  rw [←(A.tilt z .D q).1,div_le_iff₀ hz]
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le ((hJ.const_mul t).add (hI.const_mul t⁻¹)) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add (hJ.const_mul _) (hI.const_mul _),integral_const_mul,integral_const_mul]
    change t * zfun (A.M 0 .D q) (2*z) q.window + _ ≤ _
    rw [← (A.tilt (2*z) .D q).1]
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h w hw hu) (by positivity : 0 ≤ t⁻¹))).trans
    have hte : t * A.Z (2*z) .D q = ε * A.Z z .D q / 2 := by unfold t; field_simp
    rw [hte]
    apply le_of_eq
    field_simp
    ring
  · filter_upwards with a
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (a.2 w)) (Real.exp_pos _).le).trans
    convert young ht (Real.exp_pos (perturbVertex z q.window a)).le (norm_nonneg (a.2 w)) using 1
    simp only [Pi.add_apply,perturbVertex,← Real.exp_nat_mul]
    push_cast; ring_nf

end Debye.Press.Atlas
