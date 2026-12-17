import DBRatioShieldCost
/-! Uniform Gaussian all-mark control with arbitrary straight slit subsets,
including intersections and isolated pins. -/

open MeasureTheory Finset Real
noncomputable section
namespace Debye.Slits
open Grid Shell Onsager Pins
variable {n m k : ℕ} {A d t M q a g c : ℝ} {b : Wall}
  {I J H : Finset (Site n)} {P : SquareBlock n m} {L : Finset (Fin m)}


lemma slit_variance (h : Covers P L H J) (s : Fin k → Bool) (x : Fin k → Site m)
    (o : Plane) (a : ℝ) (hd : 0 < d) (ht : 0 ≤ t) (hM : t*m^2 ≤ M)
    (hG : Admits (ground (box n d A t b) H) J) :
    2*(d*breadth L x - tax d M*k) ≤ (sealed A d t b H J).dualVar (RealBox.source
      (arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s (P.put ∘ x))) := by
  have hY : (sealed A d t b H J).Grounded := ground_grounded _ _ (by rwa [compl_compl])
  apply le_trans _ (((sealed A d t b H J).dualVar_isLUB hY _).1
    ⟨(2*d) • P.inject (cape L s x),rfl⟩)
  rw [RealBox.source_apply,RealBox.q_smul,source_read,univ_eq_empty,sum_empty,zero_add]
  simp only [Pi.smul_apply,smul_eq_mul,Function.comp_apply,SquareBlock.inject_put,center,
    mul_left_comm (Grid.charge _) (2*d),← mul_assoc (Grid.charge _) (Grid.charge _),
    ← sq,charge_sq,one_mul]
  rw [← mul_sum]
  have hh := mul_le_mul_of_nonneg_left (q_le_trial h s x A b hd ht hM) (sq_nonneg (2*d))
  have hs : (2*d)^2 * stiffness d * (2*π) = 2*d := by
    unfold stiffness
    have hp := Real.pi_pos
    field_simp
    ring
  unfold tax breadth at *
  linarith only [hh,congrArg (fun r => r * (∑ i,log (rad L x i))) hs]

abbrev normal (P : SquareBlock n m) (A d t : ℝ) (b : Wall) (H J : Finset (Site n)) :=
  (sealed A d t b H J).bare.law.map P.projection

lemma proj_meas (P : SquareBlock n m) : Measurable P.projection :=
  by unfold SquareBlock.projection; fun_prop

lemma proj_char (P : SquareBlock n m) (μ : Measure (Heights n)) (s : Fin k → Bool)
    (x : Fin k → Site m) (o : Plane) (a : ℝ) :
    charArray (μ.map P.projection) (arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s x) =
      charArray μ (arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s (P.put ∘ x)) := by
  rw [charArray,charArray,integral_map (proj_meas P).aemeasurable
    (by apply Continuous.aestronglyMeasurable; unfold phase; fun_prop)]
  simp only [source_read,univ_eq_empty,sum_empty,zero_add,Function.comp_apply]
  rfl

theorem bare_L (h : Covers P L H J) (o : Plane) (bK : ℝ)
    (hd : 0 < d) (hq : 0 < q) (ha : 0 < a) (hc : 0 < c) (hs : c ≤ m*a)
    (ht : 0 ≤ t) (hM : t*m^2 ≤ M) (hG : Admits (ground (box n d A t b) H) J) :
    BareMajorant (normal P A d t b H J) o a d bK (rims L q) (kernel q)
      (exp (bK/2)*baseCost d c (tax d M)) (d/q) := by
  intro k s x
  have hY : (sealed A d t b H J).Grounded := ground_grounded _ _ (by rwa [compl_compl])
  rw [normal,proj_char,charArray_bare _ hY,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),amplitude,mul_pow,mul_pow,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (variance_to_arrows L x hd hq ha hc hs (slit_variance h s x o a hd ht hM hG))
    (by positivity)

end Debye.Slits
