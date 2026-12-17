import DBTiltLimit
import DBGridMix

/-!
# Joint signed moments with real characteristic probes under Gibbs activation

The activity is a fixed bounded weight. It may extend beyond the physical
square, to cover the outer layer of every rounded discrete square.
-/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Grid
variable {I : Type*} {l : Filter I} {ν : I → Law} {μ : Law}
  {m k : ℕ} (c : Fin m → ℝ) (f : Fin m → Test) (s : Fin k → Bool) (w : Fin k → Weight)
  (z : ℝ) (v : Weight)

def MixedLimit (l : Filter I) (ν : I → Law) (μ : Law) : Prop :=
  ∀ {m k : ℕ} (c : Fin m → ℝ) (f : Fin m → Test)
    (s : Fin k → Bool) (w : Fin k → Weight),
    Tendsto (fun i => charMixed (ν i) c f s w) l (𝓝 (charMixed μ c f s w))

lemma probeMix_norm (a : Sample) : ‖probeMix c f s w a‖ = ‖vertexProd s w a‖ := by
  rw [probeMix, norm_mul, phase_norm, one_mul]

lemma probeMix_int [IsProbabilityMeasure μ] (h : HasVertexExp μ) :
    Integrable (probeMix c f s w) μ :=
  (h.moment s w).mono (measurable_probeMix c f s w).aestronglyMeasurable
    (Eventually.of_forall fun a => (probeMix_norm c f s w a).le)

def prodPower (n : ℕ) (a : Sample) :=
  (perturbVertex z v a)^n • probeMix c f s w a

lemma prodPower_step (n : ℕ) :
    prodPower c f s w z v (n+1) = (z/2) •
      (prodPower c f (Fin.cons true s) (Fin.cons v w) z v n +
       prodPower c f (Fin.cons false s) (Fin.cons v w) z v n) := by
  funext a
  have h (b : Bool) :
      probeMix c f (Fin.cons b s) (Fin.cons v w) a =
        signed (a.2 v) b * probeMix c f s w a := by
    unfold probeMix vertexProd
    rw [Fin.prod_univ_succ]
    simp [mul_left_comm]
  have hv : signed (a.2 v) true + signed (a.2 v) false = 2*((a.2 v).re:ℂ) := by
    simp [signed, Complex.add_conj]
  rw [Pi.smul_apply, Pi.add_apply, prodPower, prodPower, prodPower, h, h, pow_succ,
    ← smul_add, ← add_mul, hv]
  simp only [perturbVertex, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring

lemma prodPower_int [IsProbabilityMeasure μ] (h : HasVertexExp μ) (n : ℕ) :
    Integrable (prodPower c f s w z v n) μ := by
  induction n generalizing k with
  | zero => unfold prodPower; simpa using probeMix_int c f s w h
  | succ n ih =>
    rw [prodPower_step]
    exact ((ih _ _).add (ih _ _)).smul _

lemma prodPower_integral [IsProbabilityMeasure μ] (h : HasVertexExp μ) (n : ℕ) :
    (∫ a, prodPower c f s w z v (n+1) a ∂μ) = (z/2) •
      ((∫ a, prodPower c f (Fin.cons true s) (Fin.cons v w) z v n a ∂μ) +
       (∫ a, prodPower c f (Fin.cons false s) (Fin.cons v w) z v n a ∂μ)) := by
  rw [prodPower_step]
  simp only [Pi.smul_apply, Pi.add_apply]
  rw [integral_smul, integral_add (prodPower_int c f _ _ z v h n)
     (prodPower_int c f _ _ z v h n)]

lemma MixedLimit.powers [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)]
    (hl : MixedLimit l ν μ) (h : HasVertexExp μ) (hv : ∀ i, HasVertexExp (ν i)) (n : ℕ) :
    Tendsto (fun i => ∫ a, prodPower c f s w z v n a ∂ν i) l
      (𝓝 (∫ a, prodPower c f s w z v n a ∂μ)) := by
  induction n generalizing k with
  | zero => simpa [prodPower, charMixed] using hl c f s w
  | succ n ih =>
    simp_rw [fun i => prodPower_integral c f s w z v (hv i) n,
      prodPower_integral c f s w z v h n]
    exact ((ih _ _).add (ih _ _)).const_smul _

theorem mix_cost [∀ i, IsProbabilityMeasure (ν i)] (h : UniformVertexExp ν l) :
    ExpMark.Budget ν l (ExpTilt.cost (probeMix c f s w) (perturbVertex z v)) := by
  have hp := ExpMark.exp_pair h w v zero_lt_one
    (show 0 < 2*|z|+1 by positivity)
  refine hp.dom (((measurable_const.mul (continuous_abs.measurable.comp (perturbVertex_meas z v))).exp).mul
     (measurable_probeMix c f s w).norm) ?_
  intro a
  rw [ExpTilt.cost, Real.norm_eq_abs, abs_of_nonneg (by positivity), probeMix_norm, one_mul]
  refine (mul_le_mul_of_nonneg_left (vertexProd_abs s w a) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hn : 0 ≤ absoluteMark v a := norm_nonneg _
  linarith [perturbVertex_abs z v a]

theorem MixedLimit.weighted [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)]
    (hl : MixedLimit l ν μ) (h : HasVertexExp μ) (hv : ∀ i, HasVertexExp (ν i))
    (hu : UniformVertexExp ν l) :
    Tendsto (fun i => ∫ a, Real.exp (perturbVertex z v a) • probeMix c f s w a ∂ν i) l
      (𝓝 (∫ a, Real.exp (perturbVertex z v a) • probeMix c f s w a ∂μ)) := by
  obtain ⟨_,hB⟩ := mix_cost c f s w z v hu
  obtain ⟨_,hb⟩ := mix_cost c f s w z v ((hasVertexExp_const μ).mpr h)
  exact ExpTilt.limit (measurable_probeMix c f s w) (perturbVertex_meas z v)
    hb.exists.choose_spec.1 hB (hl.powers c f s w z v h hv)

theorem MixedLimit.normalizer [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)]
    (hl : MixedLimit l ν μ) (h : HasVertexExp μ) (hv : ∀ i, HasVertexExp (ν i))
    (hu : UniformVertexExp ν l) :
    Tendsto (fun i => ∫ a, Real.exp (perturbVertex z v a) ∂ν i) l
      (𝓝 (∫ a, Real.exp (perturbVertex z v a) ∂μ)) := by
  have hh := hl.weighted (Fin.elim0 : Fin 0 → ℝ) Fin.elim0
    (Fin.elim0 : Fin 0 → Bool) Fin.elim0 z v h hv hu
  simp only [probeMix, Finset.univ_eq_empty, sum_empty, phase_zero, vertexProd, prod_empty,
    mul_one, Complex.real_smul, integral_complex_ofReal] at hh
  exact Filter.tendsto_ofReal_iff.mp hh

lemma tilted_mixed (μ : Law) :
    charMixed (μ.tilted (perturbVertex z v)) c f s w =
      (∫ a, Real.exp (perturbVertex z v a) ∂μ)⁻¹ •
        ∫ a, Real.exp (perturbVertex z v a) • probeMix c f s w a ∂μ := by
  rw [charMixed, integral_tilted, ← integral_smul]
  simp_rw [div_eq_inv_mul, smul_smul]

theorem MixedLimit.tilt [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)]
    (hl : MixedLimit l ν μ) (h : HasVertexExp μ) (hv : ∀ i, HasVertexExp (ν i))
    (hu : UniformVertexExp ν l) :
    MixedLimit l (fun i => (ν i).tilted (perturbVertex z v))
      (μ.tilted (perturbVertex z v)) ∧
    HasVertexExp (μ.tilted (perturbVertex z v)) ∧
    UniformVertexExp (fun i => (ν i).tilted (perturbVertex z v)) l := by
  have hn := hl.normalizer z v h hv hu
  have hp := integral_exp_pos (h.int_exp z v)
  refine ⟨?_,h.tilt z v,hu.tilt z v (half_pos hp) ?_⟩
  · intro m k c f s w
    simp_rw [tilted_mixed]
    exact (hn.inv₀ hp.ne').smul (hl.weighted c f s w z v h hv hu)
  · filter_upwards [hn.eventually (lt_mem_nhds (half_lt_self hp))] with i hi
    exact ⟨(hv i).int_exp z v, hi.le⟩

end Debye.Grid

