import DBRatioHard

/-! # Exact hard pins decrease the site Green function

The pinned law in this statement is the genuine lower-dimensional
Lebesgue density. There is no Gaussian or approximate comparison left.
-/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι) (I : ι → Prop)

def pinned := tilt volume (B.slice I 0)

lemma pinned_eval (f : InPatch I → ℝ) :
    (∫ u,f u ∂B.pinned I) = (∫ u,B.slice I 0 u * f u) / (∫ u,B.slice I 0 u) :=
  tilt_eval (ρ:=B.slice I 0) (fun u => (B.weight_pos (join I u 0)).le)
    (B.weight_cont.comp (join_cont I 0)).aemeasurable f

lemma pinned_center (i : Subtype I) : (∫ u,u i ∂B.pinned I) = 0 := by
  rw [B.pinned_eval]
  have hi := integral_neg_eq_self (fun u : InPatch I => B.slice I 0 u * u i) volume
  have he (u : InPatch I) : B.slice I 0 (-u) = B.slice I 0 u := by
    unfold slice
    rw [show join I (-u) 0 = -join I u 0 by funext k; by_cases h : I k <;> simp [join_at,h],
        B.weight_neg]
  simp only [he,Pi.neg_apply,mul_neg,integral_neg] at hi
  rw [show (∫ u,B.slice I 0 u * u i) = 0 by linarith only [hi],zero_div]

lemma pinned_dom (h : B.Grounded) (i j : Subtype I) (c : ℝ) :
    ∃ m : InPatch I → ℝ, Integrable m ∧
      ∀ u z, |B.weight (join I u z) * (u i * u j - c)| ≤ m u := by
  obtain ⟨a,ha,hd⟩ := B.dominated_weight h
  have ht : 0 < a/2 := by positivity
  let C := Real.exp B.budget * ((a/2)⁻¹+|c|)
  refine ⟨_, (integrable_radial ht).const_mul C, fun u z => ?_⟩
  have hu : |u i * u j| ≤ sqnorm u := by
    rw [abs_mul]
    nlinarith only [sqnorm_ge u i,sqnorm_ge u j,sq_nonneg (|u i|-|u j|),
      sq_abs (u i),sq_abs (u j)]
  have hv : |u i * u j - c| ≤ ((a/2)⁻¹ + |c|) * Real.exp (a/2 * sqnorm u) := by
    rw [add_mul]
    refine (abs_sub _ _).trans (add_le_add (hu.trans ?_) ?_)
    · rw [inv_mul_eq_div, le_div_iff₀ ht]
      linarith only [Real.add_one_le_exp (a/2*sqnorm u)]
    · exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp_iff.mpr
        (mul_nonneg ht.le (sqnorm_nonneg u)))
  have hw : B.weight (join I u z) ≤ Real.exp B.budget * Real.exp (-a * sqnorm u) := by
    apply (hd _).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [Real.exp_le_exp,join_sq]
    linarith only [mul_nonneg ha.le (sqnorm_nonneg z)]
  rw [abs_mul,abs_of_pos (B.weight_pos _)]
  apply (mul_le_mul hw hv (abs_nonneg _) (by positivity)).trans_eq
  rw [mul_mul_mul_comm,←Real.exp_add]
  unfold C
  congr 2
  ring

theorem pinned_down (h : B.Grounded) (i j : Subtype I) :
    fieldCov (B.pinned I) i j ≤ fieldCov B.law i.val j.val := by
  have := B.prob h
  let C := fieldCov B.law i.val j.val
  let f (x : ι → ℝ) := x i * x j - C
  let W (x : ι → ℝ) := B.weight x * f x
  have hf : Integrable f B.law := ((B.coord_L2 h i).integrable_mul
    (B.coord_L2 h j)).sub (integrable_const _)
  have hu (u : InPatch I) (z : Exterior I) :
      W (join I u z) = B.weight (join I u z) * (u i * u j - C) := by
    simp [W,f,join_at,i.property,j.property]
  obtain ⟨m,hm,hb⟩ := B.pinned_dom I h i j C
  have hc : Continuous W := B.weight_cont.mul
    (((continuous_apply i.val).mul (continuous_apply j.val)).sub (continuous_const (y:=C)))
  have hcmp : (∫ u,W (join I u 0)) ≤ 0 := by
    apply collapse_free I W hc (B.law_weight_int h hf)
      ⟨m,hm,fun u z => by rw [hu]; exact hb u z⟩
    intro L hl hl' ha
    have hlm : Measurable (fun x : ι → ℝ => L |x|) :=
      hl.comp (Measurable.of_eval fun k => continuous_abs.measurable.comp (measurable_pi_apply k))
    have hi : Integrable (fun x : ι → ℝ => L |x|) B.law :=
      (integrable_const 1).mono' hlm.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hl' _)
    have hp : Integrable (fun x => x i * x j * L |x|) B.law :=
      bounded_product ((B.coord_L2 h i).integrable_mul (B.coord_L2 h j)) hlm (fun _ => hl' _)
    have h₀ : (∫ x,f x * L |x| ∂B.law) ≤ 0 := by
      simp only [f,sub_mul]
      rw [integral_sub hp (hi.const_mul _),integral_const_mul]
      exact sub_nonpos.mpr (B.radial_down i j h hl hl' ha)
    rw [B.eval,div_le_iff₀ (B.Z_pos h),zero_mul] at h₀
    simpa only [W,mul_assoc] using h₀
  have hWi : Integrable (fun u => W (join I u 0)) :=
    hm.mono' (hc.comp (join_cont I 0)).aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs,hu]; exact hb u 0)
  have he (u : InPatch I) : B.slice I 0 u * (u i * u j) =
      W (join I u 0) + B.slice I 0 u * C := by
    rw [hu,slice]
    ring
  simp only [fieldCov,covar,B.pinned_center,mul_zero,sub_zero]
  rw [B.pinned_eval,div_le_iff₀ (B.slice_pos I h 0)]
  simp_rw [he]
  rw [integral_add hWi ((B.slice_int I h 0).mul_const _),integral_mul_const]
  change _ ≤ C * _
  linarith only [hcmp]

end Debye.RealBox
