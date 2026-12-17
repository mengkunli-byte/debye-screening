import DBRatioInvoice

/-! An exact bound for a genuine susceptibility ledger after adjoining
independent Gaussian coordinates. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox
omit [DecidableEq ι] in
lemma signed_variance (h : B.Grounded) (u : ι → ℝ) :
    (∫ x,(fieldSum u x)^2 ∂B.law) =
    ∑ i,∑ j,u i * u j * fieldCov B.law i j := by
  have := B.prob h
  have hm : (∫ x,fieldSum u x ∂B.law) = 0 := by
    rw [show fieldSum u = fun x => ∑ i,u i*x i from rfl,
      integral_finsetSum _ (fun i _ => ((B.coord_L2 h i).const_mul _).integrable
        (by norm_num))]
    simp [integral_const_mul,B.centered]
  rw [←fieldCov_sum (B.coord_L2 h),covar,hm,zero_mul,sub_zero]
  simp only [sq]

theorem ground_cost (h : Admits B Hᶜ) (ha : ∀ i,0 ≤ B.activity i) (u : ι → ℝ) :
    (∫ x,(fieldSum u x)^2 ∂(ground B H).law) ≤
      probe B Hᶜ (fun x => fieldSum u x ^ 2) + ∑ i ∈ H,u i ^ 2/2 := by
  have hg := ground_grounded _ _ h
  have hw : (∑ i∈H,u i^2/2) = ∑ i,∑ j,if i∈H ∧ i=j then u i^2/2 else 0 := by
    calc
      _ = ∑ i, if i ∈ H then u i ^ 2/2 else 0 := by
        rw [←sum_filter,filter_mem_eq_inter,univ_inter]
      _ = _ := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ H <;> simp [hi]
  rw [←probe_ground h u,signed_variance hg,signed_variance hg,hw,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hi : i ∈ H
  · by_cases he : i=j
    · subst j
      simp only [wipe,hi,↓reduceIte,zero_mul,zero_add,and_self]
      rw [←sq,div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (dummy_site h ha hi) (sq_nonneg _)
    simp [wipe,hi,he,dummy_off B hi he]
  by_cases hj : j ∈ H
  · have he : i ≠ j := fun hij => hi (hij ▸ hj)
    have hw' : fieldCov (ground B H).law i j = 0 := by
      rw [show fieldCov (ground B H).law i j = fieldCov (ground B H).law j i from
        covar_comm _ _ _]
      exact dummy_off B hj he.symm
    simp [hw',hi]
  simp [wipe,hi,hj]

theorem current_cost (h : Admits B Hᶜ) (ha : ∀ i,0 ≤ B.activity i)
    {σ : ℝ} (hs : 0 ≤ σ) :
    (current (ground B H) (ground_grounded _ _ h) σ hs).meanSquare ≤
      probe B Hᶜ (fun x => fieldSum (fun _ => σ) x ^ 2) + H.card * (σ ^ 2/2) := by
  have he := ground_cost h ha (fun _ => σ)
  rw [sum_const,nsmul_eq_mul] at he
  exact he

end Debye.Pins
