import DBLogEstimate

/-! Bilinear extension of smooth compactly supported energy. -/
open MeasureTheory Finset Set
open scoped ContDiff
noncomputable section
namespace Debye.Radial

variable {ι : Type} [Fintype ι]

lemma dot_int (u v : Test) : Integrable (dot u.1 v.1) := by
  have hc (w : Test) (e : Plane) : Continuous (fun y => fderiv ℝ w.1 y e) :=
    (w.2.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hk (w : Test) (e : Plane) : HasCompactSupport (fun y => fderiv ℝ w.1 y e) :=
    (w.2.2.fderiv ℝ).comp_left (g:=fun A : Plane →L[ℝ] ℝ => A e) rfl
  exact (((hc u (1,0)).mul (hc v (1,0))).add
    ((hc u (0,1)).mul (hc v (0,1)))).integrable_of_hasCompactSupport
      (((hk u (1,0)).mul_right (f':=fun y => fderiv ℝ v.1 y (1,0))).add
        ((hk u (0,1)).mul_right (f':=fun y => fderiv ℝ v.1 y (0,1))))

lemma pair_symm (u v : Plane → ℝ) : pair u v = pair v u := by
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by unfold dot; ring)

lemma pair_sq (u v : Test) :
    2 * pair u.1 v.1 ≤ pair u.1 u.1 + pair v.1 v.1 := by
  rw [pair, pair, pair, ← integral_const_mul, ← integral_add (dot_int u u) (dot_int v v)]
  apply integral_mono ((dot_int u v).const_mul _) ((dot_int u u).add (dot_int v v))
  intro y
  simp only [Pi.add_apply,dot]
  exact (show ∀ a b c d : ℝ, 2*(a*c+b*d) ≤ (a*a+b*b)+(c*c+d*d)
    from fun a b c d => by linarith only [sq_nonneg (a-c),sq_nonneg (b-d)]) _ _ _ _

def comb (u : ι → Test) (c : ι → ℝ) : Test :=
  ⟨fun y => ∑ i, c i * (u i).1 y, by
    apply ContDiff.sum
    exact fun i _ => contDiff_const.mul (u i).2.1, by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion (fun i => (u i).2.2))
    intro y hy
    by_contra hn
    exact hy (sum_eq_zero fun i _ => mul_eq_zero_of_right _ (by
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨i,subset_closure h⟩)))⟩

lemma comb_deriv (u : ι → Test) (c : ι → ℝ) (y e : Plane) :
    fderiv ℝ (comb u c).1 y e = ∑ i, c i * fderiv ℝ (u i).1 y e := by
  have h (i : ι) : DifferentiableAt ℝ (u i).1 y := (u i).2.1.differentiable (by simp) y
  rw [comb, fderiv_fun_sum (A:=fun i y => c i * (u i).1 y)
    (fun i _ => (h i).const_mul (c i)), _root_.sum_apply]
  exact sum_congr rfl fun i _ => by rw [fderiv_const_mul (h i)]; rfl

lemma pair_comb (u : ι → Test) (c : ι → ℝ) (v : Test) :
    pair (comb u c).1 v.1 = ∑ i, c i * pair (u i).1 v.1 := by
  have hd (y : Plane) : dot (comb u c).1 v.1 y = ∑ i, c i * dot (u i).1 v.1 y := by
    simp only [dot,comb_deriv, sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  unfold pair
  simp_rw [hd]
  rw [integral_finsetSum _ (fun i _ => (dot_int (u i) v).const_mul _)]
  exact sum_congr rfl fun _ _ => integral_const_mul _ _

end Debye.Radial
