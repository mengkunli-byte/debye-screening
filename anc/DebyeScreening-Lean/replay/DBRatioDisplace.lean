import DBRatioProper

open MeasureTheory Finset
noncomputable section
namespace Debye

theorem KernelPSD.all {Ω : Type*} {K : Ω → Ω → ℝ} (h : KernelPSD K)
    {J : Type*} [Fintype J] (X : J → Ω) (C : J → ℝ) :
    0 ≤ ∑ i, ∑ j, C i * C j * K (X i) (X j) := by
  let e := (Fintype.equivFin J).symm
  rw [← e.sum_comp]
  simp_rw [← e.sum_comp (fun j => C (e _) * C j * K (X (e _)) (X j))]
  exact h _ (X ∘ e) (C ∘ e)

theorem KernelPSD.difference {Ω X : Type*} {K : X → X → ℝ} (h : KernelPSD K)
    (P M : Ω → X) :
    KernelPSD (fun u v => K (P u) (P v) + K (M u) (M v) -
      (K (P u) (M v) + K (M u) (P v))) := by
  intro n x c
  let A (i : Fin n × Bool) := if i.2 then P (x i.1) else M (x i.1)
  let B (i : Fin n × Bool) := if i.2 then c i.1 else -c i.1
  have H := h.all A B
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, A, B, Bool.false_eq_true,
    ↓reduceIte, ← Finset.sum_add_distrib] at H
  convert H using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

namespace Aligned
variable {Ω : Type} [AddCommGroup Ω] [MeasurableSpace Ω] {μ : Measure Ω}
  [SigmaFinite μ] {ι : Type} [Fintype ι]
  (A : Aligned ι) (T : Ω →+ (ι → ℝ)) (y θ z : ι → ℝ)

omit [SigmaFinite μ] [MeasurableSpace Ω] in
theorem displaced_psd (c : Ω) : KernelPSD (fun u v =>
    A.fiber T (y + z) θ (c + u + v) * A.fiber T 0 0 (u - v) +
    A.fiber T (y - z) θ (c + u + v) * A.fiber T 0 0 (u - v) -
    (A.fiber T y θ (c + u + v) * A.fiber T z 0 (u - v) +
     A.fiber T y θ (c + u + v) * A.fiber T (-z) 0 (u - v))) := by
  let P (u : Ω) := (2 : ℝ)⁻¹ • (y + T c + z) + T u
  let M (u : Ω) := (2 : ℝ)⁻¹ • (y + T c - z) + T u
  have h := (A.replica_psd id θ).difference P M
  convert h using 1
  funext u v
  simp only [fiber, id_eq]
  have e1 : y + z + T (c+u+v) = P u + P v := by
    ext i; simp [P]; ring
  have e2 : y - z + T (c+u+v) = M u + M v := by
    ext i; simp [M]; ring
  have e3 : y + T (c+u+v) = P u + M v := by
    ext i; simp [P, M]; ring
  have e4 : M u + P v = P u + M v := by
    ext i; simp [P, M]; ring
  have e5 : z + T (u-v) = P u - M v := by
    ext i; simp [P, M]; ring
  have e6 : -z + T (u-v) = M u - P v := by
    ext i; simp [P, M]; ring
  have e7 : 0 + T (u-v) = P u - P v := by simp [P]
  have e8 : M u - M v = P u - P v := by simp [P, M]
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

/-- Exact pins. Symmetrising in the extra displacement z avoids
differentiation and avoids a delta-function limit. -/
theorem displaced (rep : Replica μ) (mT : Measurable T)
    (hi : ∀ y θ, Integrable (A.fiber T y θ) μ) :
    A.mass T y θ μ * (A.mass T z 0 μ + A.mass T (-z) 0 μ) ≤
      (A.mass T (y+z) θ μ + A.mass T (y-z) θ μ) * A.mass T 0 0 μ := by
  have h := rep (fun w =>
    A.fiber T (y + z) θ w.1 * A.fiber T 0 0 w.2 +
    A.fiber T (y - z) θ w.1 * A.fiber T 0 0 w.2 -
    (A.fiber T y θ w.1 * A.fiber T z 0 w.2 +
     A.fiber T y θ w.1 * A.fiber T (-z) 0 w.2))
    (by
      have hmeas := fun y θ => A.fiber_meas T y θ mT
      exact (((hmeas _ _).comp measurable_fst |>.mul ((hmeas _ _).comp measurable_snd)).add
        ((hmeas _ _).comp measurable_fst |>.mul ((hmeas _ _).comp measurable_snd))).sub
        (((hmeas _ _).comp measurable_fst |>.mul ((hmeas _ _).comp measurable_snd)).add
        ((hmeas _ _).comp measurable_fst |>.mul ((hmeas _ _).comp measurable_snd))))
    ((((hi _ _).mul_prod (hi _ _)).add ((hi _ _).mul_prod (hi _ _))).sub
      (((hi _ _).mul_prod (hi _ _)).add ((hi _ _).mul_prod (hi _ _))))
    (A.displaced_psd T y θ z)
  rw [integral_sub (f := fun w : Ω × Ω =>
    A.fiber T (y + z) θ w.1 * A.fiber T 0 0 w.2 + A.fiber T (y - z) θ w.1 * A.fiber T 0 0 w.2)
    (g := fun w => A.fiber T y θ w.1 * A.fiber T z 0 w.2 + A.fiber T y θ w.1 * A.fiber T (-z) 0 w.2) (((hi _ _).mul_prod (hi _ _)).add ((hi _ _).mul_prod (hi _ _)))
    (((hi _ _).mul_prod (hi _ _)).add ((hi _ _).mul_prod (hi _ _))),
    integral_add ((hi _ _).mul_prod (hi _ _)) ((hi _ _).mul_prod (hi _ _)),
    integral_add ((hi _ _).mul_prod (hi _ _)) ((hi _ _).mul_prod (hi _ _))] at h
  simp only [integral_prod_mul, sub_nonneg] at h
  rw [mul_add, add_mul]
  exact h

end Aligned
end Debye
