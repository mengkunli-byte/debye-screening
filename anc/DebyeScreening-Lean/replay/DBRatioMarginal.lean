import DBRatioAnchorMask
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid
open RealBox
variable {n k : ℕ} (P : SquareBlock n k) {d C : ℝ}

namespace SquareBlock
lemma lift_cont (hd : 0 < d) : Continuous (P.lift d) := by
  have h0 : P.lift d 0 = 0 := by
    have h := P.lift_add hd 0 0 1
    simpa using h.symm
  let L : Heights n →ₗ[ℝ] Heights n :=
    ⟨⟨P.lift d,fun x y => by simpa using P.lift_add hd x y 1⟩,
      fun t y => by simpa [h0] using P.lift_add hd 0 y t⟩
  exact L.continuous_of_finiteDimensional

lemma gaussian_read (hd : 0 < d) (x : Heights n) (f : Heights n → ℝ) :
    (box n d 0 0 .D).patch (fun i => i ∈ P.points) f x =
      ∫ u,f (P.fill d x u) ∂normalLaw k d := by
  have := Grid_normal hd k
  rw [P.patch_eq 0 hd (fun _ => Iff.rfl)]
  simp [readout,weightPhase]

theorem gaussian (hd : 0 < d) {f : Heights n → ℂ}
    (hf : Measurable f) (hb : ∀ x,‖f x‖ ≤ C) :
    Integrable (fun x => ∫ u,f (P.fill d x u) ∂normalLaw k d) (normalLaw n d) ∧
    (∫ x,f x ∂normalLaw n d) =
      ∫ x, ∫ u,f (P.fill d x u) ∂normalLaw k d ∂normalLaw n d := by
  have := Grid_normal hd k
  have := Grid_normal hd n
  have h : Integrable f (normalLaw n d) :=
    (integrable_const _).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  have h₁ (x : Heights n) : Integrable (fun u => f (P.fill d x u)) (normalLaw k d) :=
    (integrable_const C).mono' (hf.comp (P.fill_cont d x).measurable).aestronglyMeasurable
      (ae_of_all _ fun _ => hb _)
  have h₂ : Continuous (fun y : Heights n × Heights k => P.fill d y.1 y.2) :=
    ((P.lift_cont hd).comp continuous_fst).add
      (P.inject.continuous_of_finiteDimensional.comp continuous_snd)
  have h₃ : Integrable (fun x => ∫ u,f (P.fill d x u) ∂normalLaw k d) (normalLaw n d) := by
    refine (integrable_const C).mono'
      ((hf.comp h₂.measurable).stronglyMeasurable.integral_prod_right'
        (ν:=normalLaw k d)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa using integral_mono (h₁ x).norm (integrable_const C) (fun _ => hb _)
  have h₄ : (box n d 0 0 .D).Grounded := grounded _ d _ _ _ hd le_rfl (Or.inl rfl)
  refine ⟨h₃,Complex.ext ?_ ?_⟩
  · refine (integral_re h).symm.trans (Eq.trans ?_ (integral_re h₃))
    change (∫ x,(f x).re ∂normalLaw n d) =
      (∫ x,(∫ u,f (P.fill d x u) ∂normalLaw k d).re ∂normalLaw n d)
    have h₅ (x : Heights n) :
        (box n d 0 0 .D).patch (fun i => i ∈ P.points) (fun y => (f y).re) x =
        (∫ u,f (P.fill d x u) ∂normalLaw k d).re :=
      (P.gaussian_read hd x _).trans (integral_re (h₁ x))
    simp_rw [← h₅]
    refine RealBox.patch_integral _ _ (f:=fun y => (f y).re) h₄ h.re ?_
    rw [funext h₅]
    exact
      (show Integrable (fun x => (∫ u,f (P.fill d x u) ∂normalLaw k d).re)
        (normalLaw n d) from h₃.re)
  refine (integral_im h).symm.trans (Eq.trans ?_ (integral_im h₃))
  change (∫ x,(f x).im ∂normalLaw n d) =
    (∫ x,(∫ u,f (P.fill d x u) ∂normalLaw k d).im ∂normalLaw n d)
  have h₅ (x : Heights n) :
      (box n d 0 0 .D).patch (fun i => i ∈ P.points) (fun y => (f y).im) x =
      (∫ u,f (P.fill d x u) ∂normalLaw k d).im :=
    (P.gaussian_read hd x _).trans (integral_im (h₁ x))
  simp_rw [← h₅]
  refine RealBox.patch_integral _ _ (f:=fun y => (f y).im) h₄ h.im ?_
  rw [funext h₅]
  exact
    (show Integrable (fun x => (∫ u,f (P.fill d x u) ∂normalLaw k d).im)
      (normalLaw n d) from h₃.im)
end SquareBlock

namespace Anchor

lemma front_int {ρ : Measure (Heights n)} [IsFiniteMeasure ρ] (A V : ℝ)
    (i : Site n) (θ : Heights n) :
    Integrable (fun x => Real.exp (weightPhase A θ x) • front V i θ x) ρ := by
  have hm := ((weightPhase_cont (A:=A) θ).rexp.smul (front_cont V i θ)).measurable
  refine (integrable_const (Real.exp (|A| * (∑ _ : Site n,(1:ℝ)))*|V|)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_smul,front_norm,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((le_abs_self _).trans (phase_abs A θ x))) (abs_nonneg _)

def shifted (d A V : ℝ) (i : Site k) (θ x : Heights n) :=
  Real.exp (P.outer A θ x) •
    mean (normalLaw k d) A V i (P.projection (θ+P.lift d x))

theorem reroot (hd : 0 < d) (A V : ℝ) (i : Site k) (θ : Heights n) :
    Integrable (shifted P d A V i θ) (normalLaw n d) ∧
      mean (normalLaw n d) A V (P.put i) θ =
        ∫ x,shifted P d A V i θ x ∂normalLaw n d := by
  let F := fun x => Real.exp (weightPhase A θ x) • front V (P.put i) θ x
  have hf : Measurable F :=
    ((weightPhase_cont (A:=A) θ).rexp.smul (front_cont V (P.put i) θ)).measurable
  have hb (x : Heights n) :
      ‖F x‖ ≤ Real.exp (|A| * (∑ _ : Site n,(1:ℝ)))*|V| := by
    unfold F
    rw [norm_smul,front_norm,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (phase_abs A θ x))) (abs_nonneg _)
  have he (x : Heights n) :
      (∫ u,F (P.fill d x u) ∂normalLaw k d) = shifted P d A V i θ x := by
    rw [shifted,mean,←integral_smul]
    apply integral_congr_ae
    filter_upwards with u
    simp only [F,P.outer_formula,Real.exp_add,mul_smul,front,P.projected,SquareBlock.projection,
      Pi.add_apply,add_assoc]
  have H := P.gaussian hd hf hb
  rw [show (fun x => ∫ u,F (P.fill d x u) ∂normalLaw k d) =
    shifted P d A V i θ from funext he] at H
  exact H

end Anchor
end Debye.Grid
