import DBStripMeasure

/-! Fundamental-domain normalization for the actual interacting free box.
This is not a claim of association for the angular quotient. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Debye.Grid
variable {n : ℕ} (p : Site n) {d A : ℝ}

lemma strip_transfer (hd : 0 < d) (A : ℝ) (F : Heights n → ℝ)
    (hf : Measurable F) (hp : ∀ x, F (fun i => x i + (2*Real.pi)) = F x)
    (hb : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    (∫ x in strip p, (box n d A 0 .N).weight x * F x) * (∫ t, bell t) =
      (∫ x, Real.exp ((box n d A 0 .N).phaseSum x) * F x ∂quotientBare p d) *
        (anchor p d).Z * (2*Real.pi) := by
  let B := box n d A 0 .N
  let G (x : Heights n) := Real.exp (B.phaseSum x) * F x
  have hm : Measurable G :=
    ((show Continuous B.phaseSum by unfold RealBox.phaseSum; fun_prop).rexp).measurable.mul hf
  have hper (x : Heights n) : G (fun i => x i + (2*Real.pi)) = G x := by
    unfold G
    rw [hp]
    simp [RealBox.phaseSum]
  have he (x : Heights n) : ‖G x‖ ≤ Real.exp B.budget := by
    unfold G;rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hb x).1,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (hb x).2).trans
      (Real.exp_le_exp.mpr (B.phaseSum_le x))
  refine Eq.trans ?_ (strip_shape p hd hm hper he).symm
  simp only [G,B,← mul_assoc,strip_phase]

lemma strip_mass (hd : 0 < d) (A : ℝ) :
    stripZ p d A * (∫ t, bell t) =
      (∫ x, Real.exp ((box n d A 0 .N).phaseSum x) ∂quotientBare p d) *
        (anchor p d).Z * (2*Real.pi) := by
  simpa only [mul_one,stripZ] using strip_transfer p hd A (fun _ => 1)
    measurable_const (fun _ => rfl) (fun _ => ⟨zero_le_one,le_rfl⟩)

lemma strip_norm_pos (hd : 0 < d) (A : ℝ) :
    0 < ∫ x, Real.exp ((box n d A 0 .N).phaseSum x) ∂quotientBare p d := by
  have := quotientBare_prob p hd
  let B := box n d A 0 .N
  apply integral_exp_pos
  refine (integrable_const (Real.exp B.budget)).mono'
    (show Continuous (fun x => Real.exp (B.phaseSum x)) by
      unfold RealBox.phaseSum; fun_prop).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact B.phaseSum_le x

lemma stripZ_strict (hd : 0 < d) (A : ℝ) : 0 < stripZ p d A := by
  apply pos_of_mul_pos_left _ bell_pos.le
  rw [strip_mass p hd A]
  exact mul_pos (mul_pos (strip_norm_pos p hd A) ((anchor p d).Z_pos (anchored p d hd)))
    Real.two_pi_pos

theorem stripZ_pos (hd : 0 < d) (_ha : 0 ≤ A) : 0 < stripZ p d A :=
  stripZ_strict p hd A

theorem strip_int (hd : 0 < d) (ha : 0 ≤ A) :
    IntegrableOn (box n d A 0 .N).weight (strip p) := by
  by_contra hn
  have h := stripZ_pos p hd ha
  rw [stripZ,integral_undef hn] at h
  exact h.false

theorem strip_eval (hd : 0 < d) (_ha : 0 ≤ A) (F : Heights n → ℝ) (hf : Measurable F)
    (hp : ∀ (x : Heights n) (k : ℤ),F (fun i => x i + (2*Real.pi)*k) = F x)
    (hb : ∀ x,0 ≤ F x ∧ F x ≤ 1) :
    (∫ x in strip p,(box n d A 0 .N).weight x * F x) =
      stripZ p d A * ∫ x,F x ∂freeLaw p d A := by
  have hper (x : Heights n) : F (fun i => x i + 2*Real.pi) = F x := by simpa using hp x 1
  apply mul_right_cancel₀ bell_pos.ne'
  rw [strip_transfer p hd A F hf hper hb,mul_right_comm (stripZ p d A),strip_mass p hd A]
  simp only [freeLaw,integral_tilted,smul_eq_mul,div_mul_eq_mul_div]
  rw [integral_div]
  have h := strip_norm_pos p hd A
  field_simp

end Debye.Grid
#print axioms Debye.Grid.strip_eval
#print axioms Debye.Grid.stripZ_pos
