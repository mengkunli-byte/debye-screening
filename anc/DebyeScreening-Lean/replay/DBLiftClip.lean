import DBLiftMGF

/-! A pointwise majorant for the rounded gradient error.  Rare large field
increments are priced by an exponential function of the true increment. -/
noncomputable section
open MeasureTheory
namespace Debye.Lift

def clip (A x : ℝ) := max (-A) (min A x)

lemma clip_bound {A : ℝ} (hA : 0 ≤ A) (x : ℝ) : |clip A x| ≤ A :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

lemma clip_contraction {A H : ℝ} (h : |H| ≤ A) (G : ℝ) :
    |clip A G-H| ≤ |G-H| := by
  have hh := abs_le.mp h
  apply abs_le.mpr
  constructor
  · -- the lower clipping point cannot move a point past H
    have h' := (abs_le.mp (le_refl |G-H|)).1
    have he : -|G-H|+H ≤ clip A G :=
      le_trans (le_min (by linarith [abs_nonneg (G-H)]) (by linarith)) (le_max_right _ _)
    linarith
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [abs_nonneg (G-H)]) ((min_le_right _ _).trans
      (by linarith [(le_abs_self (G-H))]))

lemma clip_meas (A : ℝ) : Measurable (clip A) := by unfold clip;fun_prop
lemma int_round_meas : Measurable (round : ℝ → ℤ) := by
  simp_rw [show (round : ℝ → ℤ) = fun x => ⌊x+1/2⌋ by ext; exact round_eq _]
  fun_prop

lemma cast_abs (i : ℤ) : (i.natAbs : ℝ) = |(i:ℝ)| := by
  rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]

lemma round_bound (u : ℝ) :
    ((round (u/(2*Real.pi))).natAbs : ℝ) ≤ |u|/(2*Real.pi) + 1/2 := by
  let y := u/(2*Real.pi)
  rw [cast_abs]
  have h : |(round y : ℝ)| ≤ |y| + |y - round y| := by
    simpa [abs_sub_comm] using abs_sub y (y - (round y : ℝ))
  have h' : |y| = |u|/(2*Real.pi) := by
    rw [show y=u/(2*Real.pi) from rfl,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  rw [h'] at h
  exact h.trans (add_le_add le_rfl (abs_sub_round y))

lemma round_price {t A G H e₁ e₂ : ℝ} (ht : 0 < t) (hA : 0 < A)
    (h₁ : |e₁| ≤ Real.pi) (h₂ : |e₂| ≤ Real.pi) :
    Real.exp (t*(round ((clip A G-H-e₂+e₁)/(2*Real.pi))).natAbs) ≤
      1 + Real.exp (2*t-A) * Real.exp ((2*t+1)*|H|) +
      Real.exp ((2*A+2)*t)*(|e₁|+|e₂|+(G-H)^2) := by
  let u := clip A G-H-e₂+e₁
  have hu : |u| ≤ |clip A G-H|+|e₂|+|e₁| := by
    apply (abs_add_le _ _).trans
    exact add_le_add (abs_sub _ _) le_rfl
  have hv : (↑(round (u/(2*Real.pi))).natAbs : ℝ) ≤ A+|H|+2 := by
    have hx := (abs_sub (clip A G) H).trans (add_le_add (clip_bound hA.le G) le_rfl)
    refine (round_bound u).trans ?_
    have ht' : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    rw [←le_sub_iff_add_le,div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
    linarith only [hx,hu,h₁,h₂,Real.pi_pos,
      mul_le_mul_of_nonneg_right ht' (show 0 ≤ A+|H| by positivity)]
  by_cases h : |H| ≤ A
  · by_cases hsmall : |e₁|+|e₂|+(G-H)^2 < 1
    · have ha : |G-H| < 1 := by
        nlinarith [abs_nonneg e₁,abs_nonneg e₂,sq_abs (G-H),abs_nonneg (G-H)]
      have hc : |u| < Real.pi := by
        linarith [sq_nonneg (G-H),clip_contraction h G,Real.pi_gt_three]
      have hz : round (u/(2*Real.pi)) = 0 := by
        rw [round_eq_zero_iff,Set.mem_Ico,le_div_iff₀ (by positivity : 0 < 2*Real.pi),
          div_lt_iff₀ (by positivity : 0 < 2*Real.pi)]
        exact ⟨by linarith [(abs_lt.mp hc).1],by linarith [(abs_lt.mp hc).2]⟩
      rw [show clip A G-H-e₂+e₁=u from rfl,hz,Int.natAbs_zero,Nat.cast_zero,
        mul_zero,Real.exp_zero]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le (le_of_not_gt hsmall))
      apply Real.exp_le_exp.mpr
      rw [mul_comm (2*A+2)]
      exact mul_le_mul_of_nonneg_left (hv.trans (by linarith)) ht.le
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le zero_le_one ?_) (by positivity)
    rw [←Real.exp_add,Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_left hv ht.le).trans (by
      nlinarith [lt_of_not_ge h])

end Debye.Lift
