import DBWindCut
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Pins
open RealBox
variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] {I J : Finset ι}
  {A B : RealBox ι} {F G : (ι → ℝ) → ℝ}

namespace Quilt
variable (Q : Quilt ι κ)


open Winding

lemma periodic (B : RealBox ι) (x : ι → ℝ) (k : κ → ℤ) :
    B.phaseSum (x+Q.lift k) = B.phaseSum x := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ Q.U
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
    rw [Pi.add_apply,Q.lift_in k hj,mul_comm (2*Real.pi),Real.cos_add_int_mul_two_pi]
  rw [Pi.add_apply,Q.lift_out k hi,add_zero]

lemma periodic_weight (B : RealBox ι) (r : ℝ) (x : ι → ℝ) (k : κ → ℤ) :
    (Q.cut B r).weight (x+Q.lift k) * Real.exp (r/2*Q.wind.amplitude (x+Q.lift k)) =
      (Q.cut B r).weight x * Real.exp (r/2*Q.wind.amplitude x) := by
  rw [weight,weight,Q.periodic,←Real.exp_add,←Real.exp_add]
  congr 1
  linarith only [Q.spring_energy B r x k]

lemma leaves (y : ι → ℝ) (v : (Q.Sᶜ : Finset ι) → ℝ) :
    Q.wind.amplitude (y+put Q.Sᶜ v) = Q.wind.amplitude y := by
  apply sum_congr rfl
  intro i _
  rw [Pi.add_apply,put_not v (by simpa using Q.wind.point_in i),add_zero]

theorem spring (B : RealBox ι) (r : ℝ) : Q.wind.Spring (Q.cut B r) (r/2) := by
  intro y k
  let w : (Q.Sᶜ : Finset ι) → ℝ := fun j => Q.lift k j
  have ht : Q.wind.offset k + put Q.Sᶜ w = Q.lift k := by
    funext x
    rw [Pi.add_apply]
    by_cases hx : x ∈ Q.S
    · rw [put_not w (by simpa using hx),add_zero,Q.lift_eq k hx]
    rw [put_mem w (mem_compl.mpr hx)]
    exact (congrArg (· + Q.lift k x) (Q.wind.supp (fun i => (k i:ℝ)) x hx)).trans (zero_add _)
  have he (v : (Q.Sᶜ : Finset ι) → ℝ) : y + Q.wind.offset k + put Q.Sᶜ (v+w) =
      y + put Q.Sᶜ v + Q.lift k := by
    rw [map_add,←ht]
    abel
  unfold fibre
  rw [←integral_mul_const,←integral_mul_const,
    ←integral_add_right_eq_self (fun v => (Q.cut B r).weight (y+Q.wind.offset k+put Q.Sᶜ v) *
      Real.exp (r/2 * Q.wind.amplitude (y+Q.wind.offset k))) w]
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  change (Q.cut B r).weight (y+Q.wind.offset k+put Q.Sᶜ (v+w)) *
      Real.exp (r/2 * Q.wind.amplitude (y+Q.wind.offset k)) =
    (Q.cut B r).weight (y+put Q.Sᶜ v) * Real.exp (r/2 * Q.wind.amplitude y)
  rw [←Q.leaves (y+Q.wind.offset k) (v+w),←Q.leaves y v,he]
  exact Q.periodic_weight B r (y+put Q.Sᶜ v) k

end Quilt
end Debye.Pins
