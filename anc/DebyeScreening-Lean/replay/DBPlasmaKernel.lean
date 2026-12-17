import DBLogPlane
import DBUvKernel

/-! The charge rule and the exact ordered-pair kernel at disjoint
circle cutoffs in the plane. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Plasma
open Grid Contour Radial

variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {Q : Square} {d ε : ℝ} {X : Ω → Probe → ℝ}
  {y : Fin k → Plane}

def gas (d : ℝ) (s : Fin k → Bool) (y : Fin k → Plane) : ℝ :=
  ∏ i, ∏ j, if i = j then 1 else sep (y i) (y j) ^ (if s i = s j then d else -d)

lemma pair_exp (d : ℝ) (s : Fin k → Bool) (he : 0 < ε)
    (hy : ∀ i j, i ≠ j → 2*ε ≤ sep (y i) (y j)) (i j : Fin k) :
    Real.exp (if i = j then 0 else d * charge (s i) * charge (s j) *
      circLog ε (y i) (y j)) =
      if i = j then 1 else sep (y i) (y j) ^ (if s i = s j then d else -d) := by
  by_cases h : i = j
  · simp [h]
  have h' : 0 < sep (y i) (y j) := lt_of_lt_of_le (by positivity) (hy i j h)
  rw [ite_eq_right h,ite_eq_right h, circLog_eq he (hy i j h),Real.rpow_def_of_pos h']
  congr 1
  cases h₁ : s i <;> cases h₂ : s j <;> simp [charge] <;> ring

lemma exponent_sum (d : ℝ) (s : Fin k → Bool) (he : 0 < ε) (y : Fin k → Plane) :
    k*(Real.log ε * -d) + -response y (fun i => charge (s i)) ε d / 2 =
      ∑ i, ∑ j, if i = j then 0 else d*charge (s i)*charge (s j)*circLog ε (y i) (y j) := by
  have heq (i : Fin k) :
      (Real.log ε * -d) + (- (charge (s i) *
        ∑ j, 2*d*charge (s j) * -circLog ε (y i) (y j)))/2 =
      ∑ j, if i = j then 0 else d*charge (s i)*charge (s j)*circLog ε (y i) (y j) := by
    have h₀ : Real.log ε * -d = ∑ j : Fin k, if i = j then Real.log ε * -d else 0 := by simp
    rw [h₀,mul_sum,← sum_neg_distrib,Finset.sum_div,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : i=j
    · subst j
      cases h : s i <;> simp [charge, circLog_self he] <;> ring
    · rw [ite_eq_right hj,ite_eq_right hj]
      ring
  simp_rw [← heq]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_div, sum_neg_distrib]
  rfl

lemma kernel_off (hg : GaussianBox .P Q d μ X) (he : 0 < ε)
    (s : Fin k → Bool) (hs : ∑ i, charge (s i) ≠ 0) (hc : ∀ i, y i ∈ Q.core ε) :
    circleKernel μ X d ε s y = 0 := by
  obtain ⟨v,_,hv⟩ := hg.2.2.2 k (probes y ε) (fun i => charge (s i))
  rw [angle he hc s,ite_eq_right (by decide),angle_sum _ hs,mul_zero] at hv
  unfold probes at hv
  rw [circleKernel,hv,smul_zero]

lemma kernel_eq (hg : GaussianBox .P Q d μ X) (hd : 0 < d) (he : 0 < ε)
    (s : Fin k → Bool) (hs : ∑ i, charge (s i) = 0) (hc : ∀ i, y i ∈ Q.core ε)
    (hy : ∀ i j, i ≠ j → 2*ε ≤ sep (y i) (y j)) :
    circleKernel μ X d ε s y = (gas d s y : ℂ) := by
  obtain ⟨v,h,hv⟩ := hg.2.2.2 k (probes y ε) (fun i => charge (s i))
  have h₀ := h.unique (plane_lub he hd hc hs)
  rw [angle he hc s,ite_eq_right (by decide),hs,angleChar_zero,mul_one,h₀] at hv
  unfold probes at hv
  rw [circleKernel,hv,Complex.real_smul,← Complex.ofReal_mul,Real.rpow_def_of_pos he,
    ← Real.exp_nat_mul,← Real.exp_add,exponent_sum d s he y]
  congr 1
  simp_rw [Real.exp_sum,pair_exp d s he hy]
  rfl

end Debye.Plasma
