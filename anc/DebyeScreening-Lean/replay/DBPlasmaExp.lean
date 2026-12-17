import DBTiltLimit

/-! Double activity expansion for the neutral grand partition and marked inserts.
No interchange of two limits: absolute convergence at a larger activity
bounds every row and column by a common geometric majorant. -/

open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Plasma

def half (z : ℝ) : ℂ := (z : ℂ) / 2

def coef (z : ℝ) (i j : ℕ) : ℂ :=
  ((half z)^i / (i.factorial : ℂ)) * ((half z)^j / (j.factorial : ℂ))

def mon (q : Square) (i j : ℕ) (a : Sample) : ℂ :=
  (a.2 q.window)^i * (star (a.2 q.window))^j

def energyCost (q : Square) (z : ℝ) (F : Sample → ℂ) (a : Sample) : ℝ :=
  Real.exp (2*z * ‖a.2 q.window‖) * ‖F a‖

private lemma half_bound {z : ℝ} (hz : 0 < z) (x : ℂ) (i : ℕ) :
    ‖(half z)^i / (i.factorial : ℂ) * x^i‖ ≤
      (1/2:ℝ)^i * Real.exp (z * ‖x‖) := by
  have h := Real.pow_div_factorial_le_exp (z * ‖x‖) (by positivity) i
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  simp only [half, norm_mul, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hz, Complex.norm_natCast, show ‖(2:ℂ)‖ = 2 by simp]
  rw [← mul_div_assoc, div_mul_eq_mul_div, ← mul_pow, ← mul_pow]
  apply le_of_eq; ring

variable (q : Square) {z : ℝ} (F : Sample → ℂ)

private def entry (q : Square) (z : ℝ) (F : Sample → ℂ)
    (p : ℕ × ℕ) (a : Sample) : ℂ := coef z p.1 p.2 * (mon q p.1 p.2 a * F a)

private def geom (p : ℕ × ℕ) : ℝ := (1/2:ℝ)^p.1 * (1/2:ℝ)^p.2

private lemma summable_geom : Summable geom := by
  have h := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1:ℝ)/2 < 1 by norm_num)
  exact h.mul_of_nonneg h (fun _ => by dsimp; positivity) (fun _ => by dsimp; positivity)

private lemma entry_bound (hz : 0 < z) (p : ℕ × ℕ) (a : Sample) :
    ‖entry q z F p a‖ ≤ geom p * energyCost q z F a := by
  let x := a.2 q.window
  have h := mul_le_mul (half_bound hz x p.1) (half_bound hz (star x) p.2)
    (norm_nonneg _) (by positivity)
  rw [norm_star, mul_mul_mul_comm, ← Real.exp_add] at h
  change ‖entry q z F p a‖ ≤ _
  unfold energyCost geom entry coef mon
  rw [← mul_assoc, mul_mul_mul_comm, norm_mul, norm_mul]
  convert mul_le_mul_of_nonneg_right h (norm_nonneg (F a)) using 1
  unfold x
  rw [two_mul, add_mul]; ring

private lemma entry_sum (hz : 0 < z) (a : Sample) :
    (∑' p : ℕ × ℕ, entry q z F p a) =
      (Real.exp (z * (a.2 q.window).re) : ℂ) * F a := by
  let x := a.2 q.window
  let f (x : ℂ) (i : ℕ) := (half z * x)^i / (i.factorial : ℂ)
  have fs (x : ℂ) : HasSum (f x) (Complex.exp (half z * x)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have ht : Summable (fun p : ℕ × ℕ => f x p.1 * f (star x) p.2) := by
    refine Summable.of_norm_bounded
      (summable_geom.mul_right (Real.exp (2 * z * ‖x‖))) ?_
    intro p
    have h := entry_bound q (fun _ => 1) hz p a
    simp only [entry, energyCost, mon, coef, norm_one, mul_one] at h
    convert h using 2
    unfold f x
    simp only [mul_pow]; ring
  have h := (((fs x).mul (fs (star x)) ht).mul_right (F a))
  rw [← Complex.exp_add, ← mul_add] at h
  have hc : x + star x = ((2 * x.re : ℝ) : ℂ) := Complex.add_conj _
  rw [hc, half, Complex.ofReal_mul, Complex.ofReal_ofNat,
    show (z : ℂ)/2 * (2 * (x.re : ℂ)) = ((z * x.re : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp] at h
  refine (h.congr_fun (g := fun p => entry q z F p a) ?_).tsum_eq
  intro p
  unfold entry mon coef f x
  simp only [mul_pow]; ring

theorem activity_expansion {μ : Law} (hz : 0 < z) (hm : Measurable F)
    (hc : Integrable (energyCost q z F) μ) :
    HasSum (fun p : ℕ × ℕ => coef z p.1 p.2 *
        ∫ a, mon q p.1 p.2 a * F a ∂μ)
      (∫ a, (Real.exp (z * (a.2 q.window).re) : ℂ) * F a ∂μ) := by
  have hx : Measurable (fun a : Sample => a.2 q.window) :=
    (measurable_pi_apply _).comp measurable_snd
  have hi (p : ℕ × ℕ) : Integrable (entry q z F p) μ := by
    have hm' : Measurable (entry q z F p) := by
      unfold entry mon; fun_prop
    exact (hc.const_mul (geom p)).mono' hm'.aestronglyMeasurable
      (Eventually.of_forall (entry_bound q F hz p))
  have hs : Summable (fun p => ∫ a, ‖entry q z F p a‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      (summable_geom.mul_right (∫ a, energyCost q z F a ∂μ))
    intro p
    rw [← integral_const_mul]
    exact integral_mono (hi p).norm (hc.const_mul _) (entry_bound q F hz p)
  have h := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [entry_sum q F hz] at h
  exact h.congr_fun fun p => (integral_const_mul _ _).symm

end Debye.Plasma
#print axioms Debye.Plasma.activity_expansion
