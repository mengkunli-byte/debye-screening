import DBFoldGrad
open Finset MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Debye.Grid
open RealBox Shell
variable {n m r : ℕ} {d d₀ z : ℝ}

lemma anchor_exact (p : Site m) (hd : 0 < d) (l : Sensor.Observable (Site m)) :
    ∫ x, (l x)^2 ∂(anchor p d).law = (anchor p d).dualVar l := by
  let B := anchor p d
  have hb := anchored p d hd
  have := B.prob hb
  have hm := l.continuous_of_finiteDimensional.measurable.aemeasurable (μ := B.law)
  have hh := Measure.ext_of_complexMGF_eq hm aemeasurable_id (B.gaussian_cmgf hb (by intro; rfl) l)
  rw [Measure.map_id] at hh
  have hw : (∫ x, x^2 ∂gaussianReal 0 (B.greenVar hb l)) = B.dualVar l := by
    have he := variance_id_gaussianReal (μ:=0) (v:=B.greenVar hb l)
    rw [variance_eq_integral aemeasurable_id] at he
    simp only [id_eq,integral_id_gaussianReal,sub_zero] at he
    exact he
  rw [←hh,integral_map hm (by fun_prop)] at hw
  exact hw

lemma bare_exact (p : Site m) (hd : 0 < d) (u : Heights m) (hu : ∑ i, u i = 0) :
    ∫ x, (fieldSum u x)^2 ∂quotientBare p d = (anchor p d).dualVar (source u) := by
  have hm : Continuous (readFree (n:=m)) := by unfold readFree centered averageH; fun_prop
  have he : (fun x : Heights m × ℝ => (fieldSum u (readFree x))^2) =
      (fun x : Heights m × ℝ => (source u x.1)^2) := by
    ext x
    simp only [fieldSum, source_apply, readFree, centered, mul_add, mul_sub,
      sum_add_distrib, sum_sub_distrib, ← sum_mul, hu, zero_mul, sub_zero, add_zero]
  have := (anchor p d).prob (anchored p d hd)
  have hc : Continuous (fun x => (fieldSum u x)^2) := by unfold fieldSum; fun_prop
  rw [quotientBare, integral_map hm.aemeasurable hc.aestronglyMeasurable, he]
  rw [integral_fun_fst (fun x => (source u x)^2),anchor_exact p hd]
  simp

lemma true_bare (p : Site m) (hd : 0 < d) {A:ℝ} (ha : 0 ≤ A)
    (u : Heights m) (hu : ∑ i, u i = 0) :
    (∫ x, (fieldSum u x)^2 ∂freeLaw p d A) ≤ (anchor p d).dualVar (source u) := by
  have := quotientBare_prob p hd
  rw [←bare_exact p hd u hu]
  have he := free_square p hd A 0 0 u le_rfl (fun _ => ha) 0 hu
  simpa [sensor] using he

lemma carry_gap (p : Site m) (hd : 0 < d) {A:ℝ} (ha : 0 ≤ A)
    (hn : 0 < n) (h : Strip n (r*n) m) (f : Heights m) :
    (∫ x, (fieldSum (f - carried h f) x)^2 ∂freeLaw p d A) ≤
    204 / stiffness d * (n:ℝ)^2 * ∑ i, f i^2 := by
  have hu : ∑ i, (f - carried h f) i = 0 := by
    simp [sum_sub_distrib,carry_total hn]
  have hk : 0 < stiffness d := by unfold stiffness; positivity
  apply (true_bare p hd ha _ hu).trans
  refine dual_from_primal (anchored p d hd) _ _ (by positivity) ?_
  intro x
  rw [source_apply,anchor_base]
  refine (carry_budget hn h f x).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
  field_simp
  exact le_refl _

end Debye.Grid

