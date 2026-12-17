import DBUvCell
/-! # Gluing finitely many genuine smooth trials on nonoverlapping supports -/
open Filter Topology MeasureTheory Real Finset
open scoped ContDiff
noncomputable section
namespace Debye.Contour
open Grid Shell Radial
variable {n k : ℕ} {Q : Square} {ε a d : ℝ}

def combfn (c : Fin k → ℝ) (u : Fin k → Test) (z : Plane) := ∑ i, c i * (u i).1 z

lemma comb_support (c : Fin k → ℝ) (u : Fin k → Test) :
    tsupport (combfn c u) ⊆ ⋃ i, tsupport (u i).1 := by
  apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
  intro z hz
  by_contra he
  have hh (i : Fin k) : (u i).1 z = 0 := by
    by_contra hn
    exact he (Set.mem_iUnion.mpr ⟨i,subset_closure (show z ∈ Function.support (u i).1 from hn)⟩)
  exact hz (sum_eq_zero (fun i _ => by rw [hh, mul_zero]))

def comb (c : Fin k → ℝ) (u : Fin k → Test) : Test :=
  ⟨combfn c u, ContDiff.sum (f:=fun i z => c i * (u i).1 z)
      (fun i _ => contDiff_const.mul (u i).2.1),
    (isCompact_iUnion (fun i => show IsCompact (tsupport (u i).1) from (u i).2.2)).of_isClosed_subset
      (isClosed_tsupport _) (comb_support c u)⟩

lemma int_e2 (f : Test) : Integrable (e2 f.1) := by
  have h (v : Plane) : Integrable (fun x => (fderiv ℝ f.1 x v)^2) := by
    have hc : Continuous (fun x => fderiv ℝ f.1 x v) :=
      (f.2.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs := f.2.2.fderiv_apply ℝ v
    simp_rw [sq]
    exact (hc.mul hc).integrable_of_hasCompactSupport hs.mul_right
  exact (h (1,0)).add (h (0,1))

lemma diff_comb (c : Fin k → ℝ) (u : Fin k → Test) (z v : Plane) :
    fderiv ℝ (comb c u).1 z v = ∑ i, c i * (fderiv ℝ (u i).1 z v) := by
  have hd (i : Fin k) : DifferentiableAt ℝ (u i).1 z :=
    ((u i).2.1.differentiable (by simp)) z
  change fderiv ℝ (fun z => ∑ i, c i * (u i).1 z) z v = _
  rw [fderiv_fun_sum (A:=fun i z => c i * (u i).1 z)
    (fun i _ => (hd i).const_mul (c i)), _root_.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [fderiv_const_mul (hd i),smul_apply,smul_eq_mul]

lemma comb_e2 (c : Fin k → ℝ) (u : Fin k → Test)
    (h : ∀ i j z, z ∈ tsupport (u i).1 → z ∈ tsupport (u j).1 → i = j) (z : Plane) :
    e2 (comb c u).1 z = ∑ i, (c i)^2 * e2 (u i).1 z := by
  have hm (v : Plane) :
      (fderiv ℝ (comb c u).1 z v)^2 = ∑ i, (c i)^2 * (fderiv ℝ (u i).1 z v)^2 := by
    have hn (i : Fin k) (hh : c i * fderiv ℝ (u i).1 z v ≠ 0) :
        z ∈ tsupport (u i).1 := by
      by_contra hs
      simp [fderiv_of_notMem_tsupport ℝ hs] at hh
    rw [diff_comb, square_sum_sparse _ (fun i j hi hj => h i j z (hn i hi) (hn j hj))]
    simp only [mul_pow]
  simp only [e2,hm,mul_add,sum_add_distrib]

lemma comb_energy (s : Fin k → Bool) (u : Fin k → Test)
    (h : ∀ i j z, z ∈ tsupport (u i).1 → z ∈ tsupport (u j).1 → i = j)
    (hd : 0 < d) (S : Set Plane) :
    energy d S (comb (fun i => 2*d*Grid.charge (s i)) u) ≤
      (2*d)^2 * stiffness d * ∑ i, ∫ z, e2 (u i).1 z := by
  let c := fun i => 2*d*Grid.charge (s i)
  change stiffness d * (∫ z in S, e2 (comb c u).1 z) ≤ _
  have hnn : 0 ≤ᵐ[volume] e2 (comb c u).1 := ae_of_all _ fun z => by
    change 0 ≤ _^2+_^2
    positivity
  apply (mul_le_mul_of_nonneg_left
    (integral_mono_measure Measure.restrict_le_self hnn (int_e2 _))
    (by unfold stiffness; positivity : 0 ≤ stiffness d)).trans
  simp_rw [comb_e2 c u h, c, mul_pow,charge_sq,mul_one,← mul_sum,integral_const_mul,
    integral_finsetSum univ (fun i _ => int_e2 (u i))]
  exact le_of_eq (by ring)
end Debye.Contour
