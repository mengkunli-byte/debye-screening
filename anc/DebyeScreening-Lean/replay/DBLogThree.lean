import DBLogSized

/-! Signed triple of circles on separated neutral sites. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Radial

def freqW : Fin 3 → ℝ := ![1/3,-2,8/3]
def freqR : Fin 3 → ℝ := ![1/4,1/8,1/16]

lemma freqW_one : ∑ t, freqW t = 1 := by norm_num [Fin.sum_univ_succ,freqW]
lemma freqR_pos (t : Fin 3) : 0 < freqR t := by fin_cases t <;> norm_num [freqR]
lemma freqR_le (t : Fin 3) : freqR t ≤ 1/4 := by fin_cases t <;> norm_num [freqR]

def threeRaw := ∑ t, freqW t * ∑ s, freqW s * -Real.log (max (freqR s) (freqR t))
def threeCost : ℝ := |threeRaw| + 1
theorem threeCost_pos : 0 < threeCost := by unfold threeCost; positivity

theorem three_bound {ι : Type} [Fintype ι] (x : ι → Plane) (v : ι → ℝ)
    (hx : ∀ i j, i ≠ j → 1 ≤ sep (x i) (x j)) (hv : ∑ i,v i=0) (u : Test) :
    (4*Real.pi)*(∑ i,v i* (mean (x i) (1/4) u.1 / 3 -2 * mean (x i) (1/8) u.1 +
      (8/3)* mean (x i) (1/16) u.1)) - pair u.1 u.1 ≤
      2*Real.pi*(-(∑ i,∑ j,v i*v j*Real.log (max 1 (sep (x i) (x j)))) +
        threeCost * ∑ i,(v i)^2) := by
  classical
  have hz : ∑ p : ι × Fin 3,v p.1 * freqW p.2 = 0 := by
    simp [Fintype.sum_prod_type,←mul_sum,freqW_one,hv]
  have h := sized_bound (fun p : ι × Fin 3 => x p.1) _ (fun p => freqR p.2)
    (fun p => freqR_pos p.2) hz u
  simp only [Fintype.sum_prod_type] at h
  have he (i : ι) : (∑ t,v i*freqW t*mean (x i) (freqR t) u.1) =
      v i* (mean (x i) (1/4) u.1 / 3 -2 * mean (x i) (1/8) u.1 +
      (8/3)* mean (x i) (1/16) u.1) := by
    simp [Fin.sum_univ_succ,freqW,freqR]
    ring
  simp_rw [he] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [←sum_neg_distrib, mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [mul_sum]
  rw [sum_comm]
  have hh (j : ι) :
      (∑ t, ∑ s, v i * freqW t * (v j * freqW s *
        -mean (x i) (freqR t) (safeLog (freqR s) (x j)))) =
      -(v i * v j * Real.log (max 1 (sep (x i) (x j)))) +
        (if i = j then v i ^ 2 * threeRaw else 0) := by
    by_cases hij : i = j
    · subst j
      simp only [concentric _ (freqR_pos _),sep_dist,dist_self,max_eq_left zero_le_one,
        Real.log_one,mul_zero,neg_zero,zero_add,ite_true,threeRaw,mul_sum]
      exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring
    · have hs := hx i j hij
      have he' (t s : Fin 3) : mean (x i) (freqR t) (safeLog (freqR s) (x j)) =
          Real.log (sep (x i) (x j)) :=
        disjoint_circles (freqR_pos t) (by linarith [freqR_le t])
          (by linarith [freqR_le t,freqR_le s])
      simp only [he',←mul_sum,←sum_mul,freqW_one,max_eq_right hs,ite_eq_right hij]
      ring
  simp_rw [hh]
  rw [sum_add_distrib,sum_neg_distrib]
  simp only [sum_ite_eq,mem_univ,ite_true]
  exact add_le_add le_rfl (by
    rw [mul_comm threeCost]
    exact mul_le_mul_of_nonneg_left (by unfold threeCost; linarith [le_abs_self threeRaw]) (sq_nonneg _))

end Debye.Radial
#print axioms Debye.Radial.three_bound
