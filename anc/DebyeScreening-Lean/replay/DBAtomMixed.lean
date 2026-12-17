import DBTestLp
import DBAtomPure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Discrete mixed Fourier densities: the physical counting normalization
is allocated to the Lᵖ estimate, and the cell integrals to the moment. -/
open MeasureTheory Filter Topology Real Finset
noncomputable section
namespace Debye.Grid
open Onsager

variable {k l n : ℕ}

lemma atom_read (μ : Measure (Heights n)) (o : Plane) (a d bK : ℝ)
    (c : Fin l → ℝ) (f : Fin l → Test) (s : Fin k → Bool) (j : Fin k → Site n) :
    mixedAtom μ o a d bK c f s j =
      (amplitude d bK a)^k • charArray μ (arraySource o a c f s j) := by
  simp only [mixedAtom,jointK,atomTest,atomPhase,charArray,source_read,phase_add,
    mul_smul_comm,integral_smul]

theorem atom_eq (μ : Measure (Heights n)) [IsFiniteMeasure μ] (o : Plane) (a d bK : ℝ)
    (c : Fin l → ℝ) (f : Fin l → Test) (s : Fin k → Bool) (w : Fin k → Weight) :
    charMixed (μ.map (sample o a d bK)) c f s w =
      ∑ j : Fin k → Site n,
        (∏ i, signed (∫ x in cell o a (j i), w i x) (s i)) *
          mixedAtom μ o a d bK c f s j := by
  rw [charMixed_grid]
  apply sum_congr rfl
  intro j _
  simp only [smearing,leg,atom_read,Complex.real_smul,Complex.ofReal_pow,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  ring

theorem atom_power {q : Square} {d bK r t : ℝ} {μ : ∀ N, Measure (Heights (order q N))}
    [∀ N, IsProbabilityMeasure (μ N)] {B : ℝ}
    (hd : 0<d) (hp : 1<r) (hq : d*r≤t) (hq1 : t<1) (hB : 0≤B)
    (hb : ∀ᶠ N in atTop, BareMajorant (μ N) q.center (mesh N) d bK
      (walls t) (kernel t) B (d/t))
    (c : Fin l → ℝ) (f : Fin l → Test) (s : Fin k → Bool) :
    ∃ C : ℝ, ∀ᶠ N in atTop, (mesh N ^ 2)^k *
      ∑ j : Fin k → Row q N, ‖mixedAtom (μ N) q.center (mesh N) d bK c f s j‖^r ≤ C := by
  obtain ⟨C,hC⟩ := atom_pure hd (zero_lt_one.trans hp) hq hq1 hB hb s
  refine ⟨1+C,?_⟩
  filter_upwards [hC] with N hN
  let L : Heights (order q N) → ℂ := atomTest q.center (mesh N) c f
  let Y : Heights (order q N) → (Fin k → Row q N) → ℂ := atomPhase (mesh N) d bK s
  have hL : Measurable L := by unfold L atomTest phase screen; fun_prop
  have h₁ (x) : ‖L x‖ = 1 := phase_norm _
  have hY : Measurable (Function.uncurry Y) := by
    apply measurable_from_prod_countable_left
    intro j
    simp only [Function.uncurry,Y,atomPhase,phase]
    fun_prop
  have hM (x j) : ‖Y x j‖ ≤ ‖(amplitude d bK (mesh N))^k‖ := by
    unfold Y
    rw [atomPhase,norm_smul,phase_norm,mul_one]
  have h := Testing.mixed (μ N) Measure.count hp hL h₁ hY hM
  rw [integral_count,integral_prod _ Integrable.of_finite] at h
  simp only [integral_count] at h
  rw [Fintype.sum_prod_type] at hN
  have h₂ : ∀ t : ℝ, t ≤ 1+t^2 := fun t => by nlinarith [sq_nonneg (t-1)]
  refine (h₂ _).trans (add_le_add le_rfl ?_)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans hN

end Debye.Grid
