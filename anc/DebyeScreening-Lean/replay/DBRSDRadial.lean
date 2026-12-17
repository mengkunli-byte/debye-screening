import DBRSDMixed
import DBRatioLaw

open MeasureTheory
noncomputable section
namespace Debye

private theorem int_radial {c : ℝ} (hc : 0 < c) :
    Integrable (fun n : ℤ => Real.exp (-c * (n : ℝ)^2)) Measure.count := by
  have h : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ)^2)) := by
    apply Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hc)
    intro n
    exact_mod_cast Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) n
  rw [integrable_count_iff, summable_int_iff_summable_nat_and_neg]
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Int.cast_natCast,
    Int.cast_neg, neg_sq] using And.intro h h

theorem lattice_radial (κ : Type) [Fintype κ] {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : κ → ℤ => Real.exp (-c * ∑ i, ((x i : ℤ) : ℝ)^2)) Measure.count := by
  have h : (Measure.count : Measure (κ → ℤ)) =
      Measure.pi (fun _ : κ => (Measure.count : Measure ℤ)) := by
    refine Measure.ext_of_singleton fun _ => ?_
    simp
  rw [h]
  simp only [Finset.mul_sum, Real.exp_sum]
  exact Integrable.fintype_prod_dep (E := fun _ : κ => ℤ)
    (μ := fun _ => Measure.count) (f := fun _ x => Real.exp (-c * (x : ℝ)^2))
    (fun _ => int_radial hc)

theorem mix_radial (κ ι : Type) [Fintype κ] [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : (κ → ℤ) × (ι → ℝ) =>
      Real.exp (-c * ((∑ i, ((x.1 i : ℤ) : ℝ)^2) + ∑ i, (x.2 i)^2))) (mix κ ι) := by
  simp only [mul_add, Real.exp_add]
  exact (lattice_radial κ hc).mul_prod (RealBox.integrable_radial (ι := ι) hc)

end Debye
#print axioms Debye.mix_radial
