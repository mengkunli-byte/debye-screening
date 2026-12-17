import DBCloudAssemble
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ComplexConjugate Classical
noncomputable section
namespace Debye.Recovery.Cloud
variable {m M J k h T : ℕ} {U V : Plane} {α e : ℝ}
  {X : Type} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [BorelSpace X] {μ : Measure X} [IsGaussian μ] {F : Plane → StrongDual ℝ X}

lemma arithmetic (ha : 0≤α) (ht : α<2) (e : ℝ) {ε : ℝ} (hε : 0<ε) (J : ℕ) :
    ∃ (T h j : ℕ) (r B : ℝ),5≤T ∧ 0<h ∧ 0<j ∧ J≤j ∧ 0<r ∧
      Real.exp (8*α/((T:ℝ)-4)) + localFee α e / (h:ℝ)^2 - 1 ≤ B ∧
      travelConstant α e*((T*h:ℕ):ℝ)^2/j ≤ B ∧
      r*localFee α e+(1/r)*B+(r+(1/r)*B) ≤ ε := by
  have hC := fee_pos α e
  let r := ε/(3*(localFee α e+1))
  let B := r*ε/3
  have hr : 0<r := by unfold r; positivity
  have hb : 0<B := by unfold B; positivity
  have hx := Real.log_pos (show 1<1+B/2 by linarith)
  obtain ⟨T,hT⟩ := exists_nat_gt (5+8*α/Real.log (1+B/2))
  have ht' : (5:ℝ) ≤ T := by linarith [show 0≤8*α/Real.log (1+B/2) by positivity]
  obtain ⟨h,hh⟩ := exists_nat_gt (1+localFee α e/(B/2))
  have hh' : (1:ℝ) < h := by linarith [show 0<localFee α e/(B/2) by positivity]
  obtain ⟨j,hj⟩ := exists_nat_gt (J+travelConstant α e*((T*h:ℕ):ℝ)^2/B)
  have hj' : (J:ℝ) < j := by
    have := travel_nonneg (e:=e) ha ht
    linarith [show 0≤travelConstant α e*((T*h:ℕ):ℝ)^2/B by positivity]
  have hp : (0:ℝ)<j := lt_of_le_of_lt (by positivity) hj'
  refine ⟨T,h,j,r,B,by exact_mod_cast ht',Nat.cast_pos.mp (zero_lt_one.trans hh'),
     Nat.cast_pos.mp hp,Nat.cast_le.mp hj'.le,hr,?_,?_,?_⟩
  · have hg : Real.exp (8*α/((T:ℝ)-4)) ≤ 1+B/2 := by
      conv_rhs => rw [←Real.exp_log (by positivity : 0<1+B/2)]
      rw [Real.exp_le_exp,div_le_iff₀ (by linarith : (0:ℝ)<T-4)]
      linarith [(div_lt_iff₀ hx).mp (show 8*α/Real.log (1+B/2)<T-5 by linarith)]
    have hc : localFee α e / (h:ℝ)^2 ≤ B/2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [←div_le_iff₀' (by positivity : 0<B/2)]
      nlinarith
    linarith
  · rw [div_le_iff₀ hp,←div_le_iff₀' hb]
    linarith [Nat.cast_nonneg (α:=ℝ) J]
  · have h₁ : r*(localFee α e+1)=ε/3 := by unfold r; field_simp
    have h₂ : (1/r)*B=ε/3 := by unfold B;field_simp
    linarith
end Debye.Recovery.Cloud
