import DBAngleOrder
import DBTaylor
/-! Extend paired-product positivity to the exponential of the integral of
the perturbation. The envelope can depend on the UV cutoff. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Angular
variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    {μ : Measure Ω} {ν : Measure I} [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    {A B : ℝ} {g : I → Ω → ℝ} {f : Ω → ℝ}

lemma power (hg : Measurable (Function.uncurry g))
    (hb : ∀ i x, ‖g i x‖ ≤ B) (hf : Measurable f) (ha : ∀ x, ‖f x‖ ≤ A)
    (hp : ∀ (n : ℕ) (y : Fin n → I),
      0 ≤ ∫ x, f x * ∏ i, g (y i) x ∂μ) (m : ℕ) :
    0 ≤ ∫ x, f x * (∫ i,g i x ∂ν)^m ∂μ := by
  let u (x : Ω) := ∫ i,g i x ∂ν
  have hu : Measurable u := hg.stronglyMeasurable.integral_prod_left'.measurable
  have hb' (x : Ω) : ‖u x‖ ≤ ν.real Set.univ * B := by
    simpa only [integral_const,smul_eq_mul] using
      norm_integral_le_of_norm_le (μ:=ν) (f:=fun i => g i x) (integrable_const B)
        (ae_of_all _ fun i => hb i x)
  induction m generalizing f A with
  | zero => simpa using hp 0 Fin.elim0
  | succ m ih =>
    have hgu : Measurable (fun z : I × Ω => (f z.2 * g z.1 z.2)*u z.2^m) :=
      ((hf.comp measurable_snd).mul hg).mul ((hu.comp measurable_snd).pow_const _)
    have hi : Integrable (fun z : I × Ω => (f z.2*g z.1 z.2)*u z.2^m) (ν.prod μ) := by
      refine (integrable_const ((A*B)*(ν.real Set.univ * B)^m)).mono' hgu.aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [norm_mul,norm_mul,norm_pow]
      exact mul_le_mul (mul_le_mul (ha z.2) (hb z.1 z.2) (norm_nonneg _) ((norm_nonneg _).trans (ha z.2)))
        (pow_le_pow_left₀ (norm_nonneg _) (hb' z.2) m) (by positivity)
        (mul_nonneg ((norm_nonneg _).trans (ha z.2)) ((norm_nonneg _).trans (hb z.1 z.2)))
    have hh : 0 ≤ ∫ i, ∫ x, (f x*g i x)*u x^m ∂μ ∂ν := by
      apply integral_nonneg
      intro i
      refine ih (A:=A*B) (f:=fun x => f x*g i x)
        (hf.mul (hg.comp (measurable_const.prodMk measurable_id))) ?_ ?_
      · exact fun x => (norm_mul _ _).le.trans
          (mul_le_mul (ha x) (hb i x) (norm_nonneg _) ((norm_nonneg _).trans (ha x)))
      · intro n y
        simpa only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ, mul_assoc] using
          hp (n+1) (Fin.cons i y)
    rw [integral_integral_swap hi] at hh
    simp_rw [integral_mul_const, integral_const_mul] at hh
    simpa only [pow_succ',u, ← mul_assoc] using hh

lemma series_nonneg (hf : Measurable f) (ha : ∀ x, ‖f x‖ ≤ A)
    {u : Ω → ℝ} (hu : Measurable u) (hb : ∀ x, ‖u x‖ ≤ B)
    (hp : ∀ n : ℕ, 0 ≤ ∫ x, f x*u x^n ∂μ) :
    0 ≤ ∫ x, f x*Real.exp (u x) ∂μ := by
  let t (n : ℕ) (x : Ω) := f x * (u x^n/(n.factorial:ℝ))
  have ht (n : ℕ) : Measurable (t n) := by unfold t;fun_prop
  have hb' (n : ℕ) (x : Ω) : ‖t n x‖ ≤ A*(B^n/(n.factorial:ℝ)) := by
    dsimp only [t]
    rw [norm_mul,norm_div,norm_pow,Real.norm_natCast]
    exact mul_le_mul (ha x) (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hb x) n) (by positivity)) (by positivity)
      ((norm_nonneg _).trans (ha x))
  have hi (n : ℕ) : Integrable (t n) μ := (integrable_const _).mono'
    (ht n).aestronglyMeasurable (ae_of_all _ (hb' n))
  have hsum : Summable (fun n => ∫ x, ‖t n x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
      _ ((exp_real_sum B).mul_left A).summable
    intro n
    simpa using integral_mono (hi n).norm (integrable_const _) (hb' n)
  have he (x : Ω) : f x * Real.exp (u x) = ∑' n, t n x :=
    ((exp_real_sum (u x)).mul_left (f x)).tsum_eq.symm
  simp_rw [he]
  rw [←integral_tsum_of_summable_integral_norm hi hsum]
  apply tsum_nonneg
  intro n
  simp only [t, ← mul_div_assoc, integral_div]
  exact div_nonneg (hp n) (by positivity)
theorem exp_positive (hg : Measurable (Function.uncurry g))
    (hb : ∀ i x, ‖g i x‖ ≤ B) (hf : Measurable f) (ha : ∀ x, ‖f x‖ ≤ A)
    (hp : ∀ (n : ℕ) (y : Fin n → I),
      0 ≤ ∫ x, f x * ∏ i, g (y i) x ∂μ) (ν : Measure I) [IsFiniteMeasure ν] :
    0 ≤ ∫ x, f x * Real.exp (∫ i,g i x ∂ν) ∂μ := by
  refine series_nonneg hf ha hg.stronglyMeasurable.integral_prod_left'.measurable
    (B:=ν.real Set.univ * B) ?_ (power hg hb hf ha hp)
  intro x
  simpa only [integral_const,smul_eq_mul] using
    norm_integral_le_of_norm_le (μ:=ν) (f:=fun i => g i x) (integrable_const B)
      (ae_of_all _ fun i => hb i x)
end Debye.Angular
