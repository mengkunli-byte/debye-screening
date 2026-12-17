import DBRatioGap

open MeasureTheory
noncomputable section
namespace Debye.Grid.Anchor
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B C D : ℝ} {u v : Ω → ℝ} {f g : Ω → ℂ}

theorem value (h : SqBound μ (fun x => Real.exp (u x)) A)
    (hf : ∀ x,‖f x‖ ≤ C) (hc : 0 ≤ C)
    (hi : Integrable (fun x => Real.exp (u x) • f x) μ) :
    ‖∫ x,Real.exp (u x) • f x ∂μ‖ ≤ A*C := by
  have hu := h.mem.integrable (by norm_num)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hi.norm (hu.mul_const C) ?_).trans ?_)
  · intro x
    dsimp only
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hf x) (Real.exp_pos _).le
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans h.first) hc

theorem difference (h₁ : SqBound μ (fun x => Real.exp (u x)) A)
    (h₂ : SqBound μ (fun x => Real.exp (v x)) A)
    (h₃ : SqBound μ (fun x => u x-v x) B)
    (hf : ∀ x,‖f x‖ ≤ C) (hd : ∀ x, ‖f x - g x‖ ≤ D) (hc : 0 ≤ C) (hp : 0 ≤ D)
    (hi : Integrable (fun x => Real.exp (u x) • f x) μ)
    (hj : Integrable (fun x => Real.exp (v x) • g x) μ) :
    ‖(∫ x,Real.exp (u x) • f x ∂μ)-(∫ x,Real.exp (v x) • g x ∂μ)‖ ≤
      B*(A+A)*C + A*D := by
  have h₄ := h₁.triangle h₂
  have ht : Integrable (fun x =>
      |u x-v x| * |Real.exp (u x) + Real.exp (v x)| * C) μ :=
    (h₃.mem.abs.integrable_mul h₄.mem.abs).mul_const C
  have hs := (h₂.mem.integrable (by norm_num)).mul_const D
  rw [← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hi.sub hj).norm (ht.add hs) ?_).trans ?_)
  · intro x
    simp only [Pi.add_apply,Pi.sub_apply]
    rw [show Real.exp (u x) • f x - Real.exp (v x) • g x =
        (Real.exp (u x) - Real.exp (v x)) • f x + Real.exp (v x) • (f x - g x) by
          rw [sub_smul,smul_sub];abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos (v x)),abs_of_pos (add_pos
        (Real.exp_pos _) (Real.exp_pos _))]
    exact add_le_add (mul_le_mul (exp_gap _ _) (hf x) (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (hd x) (Real.exp_pos _).le)
  simp only [Pi.add_apply]
  rw [integral_add ht hs,integral_mul_const,integral_mul_const]
  exact add_le_add (mul_le_mul_of_nonneg_right (h₃.cs_abs h₄) hc)
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h₂.first) hp)

end Debye.Grid.Anchor
