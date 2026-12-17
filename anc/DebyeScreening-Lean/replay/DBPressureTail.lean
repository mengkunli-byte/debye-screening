import DBPressureScale
import DBAnglePositive

/-! An L¹ small-set estimate with arbitrarily small additive error. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye.Press
open Marks Grid Onsager Contour Energy
variable {w : Weight} {q : Square} {d z p R ε : ℝ}

lemma wt_norm (hw : Positive w) (x : Plane) : ‖w x‖ = (w x).re := by
  have he : ((w x).re : ℂ) = w x := by apply Complex.ext <;> simp [(hw x).1]
  rw [←he,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re,abs_of_nonneg (hw x).2]

lemma wt_int (q : Square) (w : Weight) : Integrable (fun x => (w x).re) (area q) := by
  obtain ⟨B,hB⟩ := w.bdd
  exact (integrable_const B).mono' (Complex.continuous_re.measurable.comp w.meas).aestronglyMeasurable
    (ae_of_all _ fun x => (Complex.abs_re_le_norm _).trans (hB x))

lemma weight_mass (q : Square) (_hw : Positive w) (hu : ∀ x, (w x).re ≤ 2) :
    (∫ x in q.inside, (w x).re) ≤ (edge q)^2 * 2 := by
  change (∫ x, (w x).re ∂area q) ≤ _
  simpa only [integral_const, smul_eq_mul, area_mass] using
    integral_mono (μ:=area q) (wt_int q w) (integrable_const (2:ℝ)) hu

lemma kern_trunc (hR : 0 < R) (hp : 1 < p) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hh : u ≤ 4) : u * v ≤ R*u + 4*R^(1-p)*v^p := by
  by_cases h : v ≤ R
  · exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left h hu).trans_eq (mul_comm _ _))
      (by positivity)
  have h' : 0 < v := by linarith
  apply le_add_of_nonneg_of_le (by positivity)
  have hn := Real.rpow_le_rpow_of_nonpos hR (le_of_not_ge h) (show 1-p ≤ 0 by linarith)
  have hl := mul_le_mul_of_nonneg_right (mul_le_mul hh hn (by positivity) (by norm_num))
    (show 0 ≤ v^p by positivity)
  rwa [mul_assoc u,←Real.rpow_add h',sub_add_cancel,Real.rpow_one] at hl

lemma trunc_sq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
    (hg : GaussianBox .D q d μ X) (he : 0 < ε) (hp : 1 < p) (hR : 0 < R)
    (hw : Positive w) (hu : ∀ x, (w x).re ≤ 2) :
    ‖∫ a, vertexProd (diagonalSign 1) (fun _ => w) a ∂cutLaw q d ε μ X‖ ≤
      R * ((edge q)^2 * 2) * (∫ x in q.inside,(w x).re)
        + 4 * R^(1-p) * ∫ y, ‖circleKernel μ X d ε (diagonalSign 1) y‖^p ∂cores q ε 2 := by
  have := cores_finite q ε 2
  have := q.core_finite ε
  let U (y : Fin 2 → Plane) := ∏ i, (w (y i)).re
  have hU (y) : 0 ≤ U y := prod_nonneg fun i _ => (hw _).2
  have hu4 (y) : U y ≤ 4 := by
    apply le_trans (prod_le_prod₀ (s:=univ) (fun i _ => (hw (y i)).2) (fun i _ => hu (y i)))
    norm_num
  have hI : Integrable U (cores q ε 2) := by
    refine (integrable_const (4:ℝ)).mono' (Finset.measurable_prod _ fun i _ =>
      Complex.continuous_re.measurable.comp (w.meas.comp (measurable_pi_apply i))).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hU y)]; exact hu4 _
  have hi := hg.kernel_int he (diagonalSign 1) (by linarith : 0 ≤ p)
  rw [hg.circle_prod he]
  apply (norm_integral_le_of_norm_le
    ((hI.const_mul R).add (hi.const_mul (4*R^(1-p)))) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add (hI.const_mul R) (hi.const_mul _),integral_const_mul,integral_const_mul]
    apply add_le_add_left
    rw [mul_assoc R]
    apply mul_le_mul_of_nonneg_left _ hR.le
    unfold U cores
    rw [integral_fintype_prod_eq_prod (fun _ : Fin 2 => fun x : Plane => (w x).re),
      prod_const,card_univ,Fintype.card_fin,sq]
    have hs : q.core ε ⊆ q.inside := fun y hy => (lt_add_of_pos_right _ he).trans
      (show ‖y-q.center‖+ε < q.radius from hy)
    have hl : (∫ x in q.core ε,(w x).re) ≤ ∫ x in q.inside,(w x).re :=
      setIntegral_mono_set (wt_int q w) (ae_of_all _ fun x => (hw x).2) hs.eventuallyLE
    exact mul_le_mul (hl.trans (weight_mass q hw hu)) hl (integral_nonneg fun x => (hw x).2)
      (by positivity)
  · exact ae_of_all _ fun y => by
      simp only [norm_mul,markedWeight,norm_prod,signed_norm,wt_norm hw]
      exact kern_trunc hR hp (hU y) (norm_nonneg _) (hu4 y)

end Debye.Press
