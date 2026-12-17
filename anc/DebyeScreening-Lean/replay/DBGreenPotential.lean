import DBGreenProbe

/-! Local responses of a sum of disjoint regularized logarithms. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.GreenCut
open Radial

variable {k : ℕ} {R a d : ℝ} {b : Wall} {q : Square} {f : Test}
  {x : Fin k → Plane} (C : ∀ i, GreenCut (x i) R) {c : Fin k → ℝ}

def sumU (c : Fin k → ℝ) (ha : 0 < a) (n : ℕ) : Test :=
  comb (fun i => (C i).u ha n) c

lemma sumU_support (hx : ∀ i, x i ∈ q.core R) (c : Fin k → ℝ) (ha : 0 < a) (n : ℕ) :
    tsupport (sumU C c ha n).1 ⊆ q.inside := by
  refine Subset.trans (b:=⋃ i, tsupport ((C i).u ha n).1) ?_
    (iUnion_subset fun i => ((C i).u_support ha n).trans (support_ball (hx i)))
  refine closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
  intro y hy
  by_contra h
  exact hy (Finset.sum_eq_zero (s:=Finset.univ) (fun i _ =>
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun hi => h (mem_iUnion.mpr ⟨i,hi⟩)))))

lemma sep_out (hs : distinct x R) {i j : Fin k} (hij : i ≠ j)
    (ha : 0 < a) (n : ℕ) (y : Plane) (hy : sep y (x i) ≤ R) :
    y ∉ tsupport ((C j).u ha n).1 := by
  intro hm
  have h := (C j).u_support ha n hm
  have ht := sep_tri (x i) y (x j)
  rw [sep_symm (x i) y] at ht
  linarith [hs i j hij,show sep y (x j) ≤ R from h]

lemma u_cross (hs : distinct x R) {i j : Fin k} (hij : i ≠ j)
    (ha : 0 < a) (n : ℕ) :
    pair ((C i).u ha n).1 ((C j).u ha n).1 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with y
  by_cases h : y ∈ tsupport ((C i).u ha n).1
  · have hj := sep_out C hs hij ha n y ((C i).u_support ha n h)
    simp [dot,fderiv_of_notMem_tsupport ℝ hj]
  · simp [dot,fderiv_of_notMem_tsupport ℝ h]

lemma g_self {p : Plane} (D : GreenCut p R) (ha : 0 < a) (h : a < R/4)
    {n : ℕ} (hn : (rad n)⁻¹ < R/12) :
    (∫ y, (D.u ha n).1 y * D.g.1 y) = -D.E := by
  have h₁ := D.u_comm ha h hn (D.u ha n)
  have h₂ := D.u_comm_energy ha h hn
  rw [h₂,add_right_inj] at h₁
  simp_rw [mul_comm ((D.u ha n).1 _) (D.g.1 _)]
  rw [neg_mul,neg_mul_eq_mul_neg] at h₁
  linarith only [mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0) h₁]

lemma g_U (hs : distinct x R) (ha : 0 < a) (h : a < R/4)
    {n : ℕ} (hn : (rad n)⁻¹ < R/12) (i : Fin k) :
    (∫ y, (sumU C c ha n).1 y * (C i).g.1 y) = c i * (-(C i).E) := by
  rw [← g_self (C i) ha h hn,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change (∑ j, c j * ((C j).u ha n).1 y) * _ = _
  rw [Finset.sum_mul,Finset.sum_eq_single i]
  · ring
  · intro j _ hj
    by_cases hi : (C i).g.1 y = 0
    · rw [hi,mul_zero]
    have hp := (C i).g_support (subset_tsupport _ hi)
    rw [image_eq_zero_of_notMem_tsupport (sep_out C hs (Ne.symm hj) ha n y hp),mul_zero,zero_mul]
  · simp

lemma mean_U (hs : distinct x R) (ha : 0 < a) (h : a < R/4)
    (n : ℕ) (i : Fin k) :
    mean (x i) a (sumU C c ha n).1 = c i * mean (x i) a ((C i).u ha n).1 := by
  rw [← scale_mean]
  apply Real.circleAverage_congr_sphere
  intro z hz
  have hp : sep (z.re,z.im) (x i) = a :=
    (sep_dist _ _).trans ((Metric.mem_sphere.mp hz).trans (abs_of_pos ha))
  change (∑ j, c j * ((C j).u ha n).1 (z.re,z.im)) = c i * _
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    rw [image_eq_zero_of_notMem_tsupport (sep_out C hs (Ne.symm hj) ha n _ (hp.trans_le (by linarith))),mul_zero]
  · simp

lemma pair_U (hs : distinct x R) (ha : 0 < a) (n : ℕ) :
    pair (sumU C c ha n).1 (sumU C c ha n).1 =
      ∑ i, (c i)^2 * pair ((C i).u ha n).1 ((C i).u ha n).1 := by
  unfold sumU
  rw [pair_comb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_symm,pair_comb,Finset.sum_eq_single i]
  · ring
  · intro j _ hj
    rw [u_cross C hs hj ha n,mul_zero]
  · simp

def regularizedF (b : Wall) (q : Square) (f : Test) (c : Fin k → ℝ) (v : Test) :=
  (Probe.test (smooth f C c)).read q (centerProbe b q v)

lemma U_weak (ha : 0 < a) (h : a < R/4) (hx : ∀ i, x i ∈ q.core R)
    (b : Wall) (f : Test) (c : Fin k → ℝ) (v : Test) :
    Tendsto (fun n => (2*Real.pi)⁻¹ * pair (sumU C c ha n).1 v.1) atTop
      (𝓝 (circular b q f x c a v - regularizedF C b q f c v)) := by
  rw [regularizedF,circular_eq ha h hx,smooth_eq C hx]
  have ht := tendsto_finsetSum Finset.univ (fun i _ => ((C i).u_weak ha h v).const_mul (c i))
  simp only [sumU,pair_comb,mul_sub,add_sub_add_left_eq_sub,Finset.mul_sum]
  simp only [mul_sub,Finset.sum_sub_distrib] at ht
  simp_rw [mul_comm (v.1 _) ((C _).g.1 _)]
  refine ht.congr fun n => Finset.sum_congr rfl fun i _ => ?_
  ring

def defect (C : ∀ i, GreenCut (x i) R) (c : Fin k → ℝ) (a : ℝ) :=
  ∑ i, (c i)^2 * (-Real.log a + (C i).E)

lemma U_energy (ha : 0 < a) (h : a < R/4) (hs : distinct x R) (c : Fin k → ℝ) :
    Tendsto (fun n => (2*Real.pi)⁻¹ * pair (sumU C c ha n).1 (sumU C c ha n).1)
      atTop (𝓝 (defect C c a)) := by
  simp only [pair_U C hs,Finset.mul_sum,defect]
  exact (tendsto_finsetSum Finset.univ (fun i _ => ((C i).u_energy ha h).const_mul (c i ^ 2))).congr
    fun _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

end Debye.GreenCut
