import DBRatioCoercive

open MeasureTheory Finset
noncomputable section
namespace Debye.Aligned
open RealBox
variable {κ ι α : Type} [Fintype κ] [Fintype ι] [Fintype α]
variable {A : Aligned α} {T : LatentSpan κ ι →ₗ[ℝ] (α → ℝ)}

private lemma sq_exp (z t : ℝ) {a : ℝ} (ha : 0 < a) :
    (t+z)^2 ≤ (2/a + 2*t^2)*Real.exp (a*z^2) := by
  have h1 := Real.add_one_le_exp (a*z^2)
  have h2 : z^2 ≤ Real.exp (a*z^2) / a := by
    rw [le_div_iff₀ ha]
    linarith
  have h3 : 1 ≤ Real.exp (a*z^2) := Real.one_le_exp (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
  rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
  linarith only [sq_nonneg (t-z), h4,h2]

theorem Proper.bound (h : A.Proper T) (y θ : α → ℝ) (L : (α → ℝ) →ₗ[ℝ] ℝ) :
    ∃ a C : ℝ, 0 < a ∧ ∀ x : Latent κ ι,
      A.fiber (along T) y θ x * Real.exp (a * (L (along T x))^2) ≤
        C * Real.exp (-a * ((∑ i, ((x.1 i : ℤ) : ℝ)^2) + ∑ i, (x.2 i)^2)) := by
  obtain ⟨c, hc, hb⟩ := h.dom A T L
  refine ⟨c/4, Real.exp ((∑ i, A.activity i) + A.q y / 2), by positivity, fun x => ?_⟩
  rw [fiber, weight, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  let z := along T x
  have hp := A.par (y+z) y
  rw [add_sub_cancel_left] at hp
  have hq := h.nonneg (y+z+y)
  have hd : (∑ i, A.activity i * Real.cos ((y+z) i + θ i)) ≤ ∑ i, A.activity i :=
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (A.nonneg _) (Real.cos_le_one _)
  have he : c * ((∑ i, ((x.1 i : ℤ) : ℝ)^2) + (∑ i, (x.2 i)^2) + (L z)^2) ≤ A.q z :=
    hb ((fun i => (x.1 i : ℝ)), x.2)
  change (∑ i, A.activity i * Real.cos ((y+z) i + θ i)) - A.q (y+z)/2 +
      c/4 * (L z)^2 ≤ _
  linarith only [hd, he, hp, hq]

theorem Proper.fiber_int (h : A.Proper T) (y θ : α → ℝ) :
    Integrable (A.fiber (along T) y θ) (mix κ ι) := by
  obtain ⟨a,C,ha,hb⟩ := h.bound y θ 0
  apply ((mix_radial κ ι ha).const_mul C).mono'
    (A.fiber_meas _ _ _ (along_meas T)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (A.fiber_pos _ _ _ _)]
  simpa using hb x

theorem Proper.risk_int (h : A.Proper T) (y θ : α → ℝ) (L : (α → ℝ) →ₗ[ℝ] ℝ) (m : ℝ) :
    Integrable (A.risk (along T) y θ L m) (mix κ ι) := by
  obtain ⟨a,C,ha,hb⟩ := h.bound y θ L
  let t := L y - m
  apply ((mix_radial κ ι ha).const_mul ((2/a+2*t^2)*C)).mono'
    (A.risk_meas _ _ _ (along_meas T) L m).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, risk, abs_of_nonneg (mul_nonneg (A.fiber_pos _ _ _ _).le (sq_nonneg _)),
    map_add, show L y + L (along T x) - m = t + L (along T x) by unfold t; ring]
  refine (mul_le_mul_of_nonneg_left (sq_exp _ _ ha) (A.fiber_pos _ _ _ _).le).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x) (by positivity)

instance mix_ne_zero (κ ι : Type) [Fintype κ] [Fintype ι] : NeZero (mix κ ι) := by
  refine ⟨Measure.measure_univ_pos.mp ?_⟩
  rw [← Set.univ_prod_univ, mix, Measure.prod_prod]
  exact ENNReal.mul_pos (Measure.measure_univ_pos.mpr Measure.count_ne_zero'').ne'
    (Measure.measure_univ_pos.mpr (NeZero.ne _)).ne'

theorem Proper.precision (h : A.Proper T) (y θ : α → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (L : (α → ℝ) →ₗ[ℝ] ℝ) :
    (A.increase s hs L).mass (along T) y θ (mix κ ι) /
      (A.increase s hs L).mass (along T) 0 0 (mix κ ι) ≤
    A.mass (along T) y θ (mix κ ι) / A.mass (along T) 0 0 (mix κ ι) := by
  exact A.precision _ _ _ (replica_mix κ ι) (along_meas T)
    (h.fiber_int y θ) (h.fiber_int 0 0) hs L

theorem Proper.zero_optimal (h : A.Proper T) (y θ : α → ℝ)
    (L : (α → ℝ) →ₗ[ℝ] ℝ) (m : ℝ) :
    (∫ x, A.risk (along T) 0 0 L 0 x ∂mix κ ι) / A.mass (along T) 0 0 (mix κ ι) ≤
      (∫ x, A.risk (along T) y θ L m x ∂mix κ ι) / A.mass (along T) y θ (mix κ ι) :=
  A.zero_optimal _ _ _ (replica_mix κ ι) (along_meas T) (h.fiber_int y θ)
    (h.fiber_int 0 0) L m (h.risk_int y θ L m) (h.risk_int 0 0 L 0)

omit [Fintype κ] [Fintype ι] in
theorem Proper.raise (h : A.Proper T)
    {s : ℝ} (hs : 0 ≤ s) (L : (α → ℝ) →ₗ[ℝ] ℝ) : (A.increase s hs L).Proper T where
  hom t x := by
    simp only [increase, map_smul, smul_eq_mul, h.hom]; ring
  nonneg x := add_nonneg (h.nonneg x) (by positivity)
  pos x hx := add_pos_of_pos_of_nonneg (h.pos x hx) (by positivity)

omit [Fintype κ] [Fintype ι] in
theorem _root_.Debye.RealBox.proper (B : RealBox α)
    (hg : B.Grounded) (ha : ∀ i, 0 ≤ B.activity i)
    (hi : Function.Injective T) : (B.aligned ha).Proper T where
  hom := B.q_smul
  nonneg x := by
    by_cases hx : x = 0
    · simp [hx, aligned, RealBox.q]
    · exact (B.q_pos hg hx).le
  pos x hx := B.q_pos hg (fun he => hx (hi (he.trans (map_zero T).symm)))

end Debye.Aligned
