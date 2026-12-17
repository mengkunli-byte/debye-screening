import DBRatioLaw
import DBRatioPin

/-! Coordinate Lipschitz estimates are proved sufficient on the true
unbounded real configuration space. No boundedness or moment condition is
imposed on the observables themselves. -/
open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace Debye

variable {ι : Type} [Fintype ι]
def CoordLip (a : ι → ℝ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ a i * |x i - y i|

def fieldSum (a : ι → ℝ) (x : ι → ℝ) := ∑ i, a i * x i

variable {a b : ι → ℝ} {f g : (ι → ℝ) → ℝ}
  {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]

lemma CoordLip.full (h : CoordLip a f) (x y : ι → ℝ) :
    |f x - f y| ≤ ∑ i, a i * |x i - y i| := by
  classical
  let z (S : Finset ι) (i : ι) := if i ∈ S then x i else y i
  have bound (S : Finset ι) : |f (z S) - f y| ≤ ∑ i ∈ S, a i * |x i - y i| := by
    induction S using Finset.induction_on with
    | empty => simp [z]
    | @insert i S hi ih =>
      have hb := h i (z (insert i S)) (z S) (by intro j hj; simp [z, hj])
      have hxi : z (insert i S) i = x i := by simp [z]
      have hyi : z S i = y i := by simp [z, hi]
      rw [hxi, hyi] at hb
      rw [sum_insert hi]
      exact (abs_sub_le _ _ _).trans (add_le_add hb ih)
  simpa [z] using bound univ

lemma CoordLip.cont (h : CoordLip a f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun y : ι → ℝ => ∑ i, a i * |y i - x i|) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : ι → ℝ => ∑ i, a i * |y i - x i|) := by fun_prop
    simpa using hc.tendsto x
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => by rw [Real.norm_eq_abs]; exact h.full _ _) hz

lemma CoordLip.envelopes (h : CoordLip a f) :
    Monotone (fieldSum a + f) ∧ Monotone (fieldSum a - f) := by
  have bound {x y : ι → ℝ} (he : x ≤ y) : |f y - f x| ≤ fieldSum a y - fieldSum a x := by
    refine (h.full y x).trans ?_
    rw [fieldSum, fieldSum, ← sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_of_nonneg (sub_nonneg.mpr (he i)), mul_sub]
  constructor
  · intro x y he
    simp only [Pi.add_apply]
    linarith only [(abs_le.mp (bound he)).1]
  · intro x y he
    simp only [Pi.sub_apply]
    linarith only [(abs_le.mp (bound he)).2]

omit [IsFiniteMeasure μ] in
lemma fieldSum_mem (a : ι → ℝ) (hi : ∀ i, MemLp (fun x => x i) 2 μ) :
    MemLp (fieldSum a) 2 μ :=
  memLp_finsetSum univ (fun i _ => (hi i).const_mul (a i))

lemma CoordLip.mem (h : CoordLip a f) (hi : ∀ i, MemLp (fun x => x i) 2 μ) :
    MemLp f 2 μ := by
  have hS : MemLp (fun x : ι → ℝ => ∑ i, a i * |x i|) 2 μ :=
    memLp_finsetSum univ (fun i _ => (hi i).abs.const_mul (a i))
  apply (hS.add (memLp_const |f 0|)).mono' h.cont.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, Pi.add_apply]
  have h' := h.full x 0
  simp only [Pi.zero_apply, sub_zero] at h'
  have ht := abs_add_le (f x - f 0) (f 0)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add_left h' _)

def fieldCov (μ : Measure (ι → ℝ)) (i j : ι) :=
  covar μ (fun x => x i) (fun x => x j)

lemma fieldSum_cov (hi : ∀ i, MemLp (fun x => x i) 2 μ)
    (a : ι → ℝ) (hg : MemLp g 2 μ) :
    covar μ (fieldSum a) g = ∑ i, a i * covar μ (fun x => x i) g := by
  simp only [covar, fieldSum, Finset.sum_mul, mul_sub]
  rw [integral_finsetSum (f := fun i x => a i * x i * g x) _ (fun i _ => ((hi i).const_mul (a i)).integrable_mul hg),
    integral_finsetSum _ (fun i _ => ((hi i).const_mul (a i)).integrable (by norm_num)),
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc, integral_const_mul]

lemma fieldCov_sum (hi : ∀ i, MemLp (fun x => x i) 2 μ)
    (a b : ι → ℝ) : covar μ (fieldSum a) (fieldSum b) =
      ∑ i, ∑ j, a i * b j * fieldCov μ i j := by
  rw [fieldSum_cov hi a (fieldSum_mem b hi)]
  apply sum_congr rfl
  intro i _
  rw [covar_comm,fieldSum_cov hi b (hi i), mul_sum]
  apply sum_congr rfl
  intro j _
  rw [covar_comm, fieldCov, mul_assoc]

omit [Fintype ι] in
lemma PosAssoc.fieldCov_nonneg (h : PosAssoc μ)
    (hi : ∀ i, MemLp (fun x => x i) 2 μ) (i j : ι) : 0 ≤ fieldCov μ i j :=
  h.sq (fun _ _ he => he _) (fun _ _ he => he _) (hi i) (hi j)

theorem PosAssoc.newman (h : PosAssoc μ) (hi : ∀ i, MemLp (fun x => x i) 2 μ)
    (hf : CoordLip a f) (hg : CoordLip b g) :
    |covar μ f g| ≤ ∑ i, ∑ j, a i * b j * fieldCov μ i j := by
  rw [← fieldCov_sum hi]
  exact h.envelope (fieldSum_mem _ hi) (fieldSum_mem _ hi) (hf.mem hi) (hg.mem hi)
    hf.envelopes.1 hf.envelopes.2 hg.envelopes.1 hg.envelopes.2

theorem RealBox.newman (B : RealBox ι) (h : B.Grounded)
    (hf : CoordLip a f) (hg : CoordLip b g) :
    |covar B.law f g| ≤ ∑ i, ∑ j, a i * b j * fieldCov B.law i j := by
  have := B.prob h
  exact (B.assoc h).newman (B.coord_L2 h) hf hg

lemma RealBox.weight_neg (B : RealBox ι) (x : ι → ℝ) : B.weight (-x) = B.weight x := by
  have hq : B.q (-x) = B.q x := by
    simpa using B.q_smul (-1) x
  simp [RealBox.weight, RealBox.phaseSum, hq]

lemma RealBox.centered (B : RealBox ι) (i : ι) : (∫ x, x i ∂B.law) = 0 := by
  rw [B.eval]
  have h := integral_neg_eq_self (fun x : ι → ℝ => B.weight x * x i) volume
  simp only [B.weight_neg, Pi.neg_apply, mul_neg, integral_neg] at h
  have he : (∫ x : ι → ℝ, B.weight x * x i) = 0 := by linarith only [h]
  rw [he,zero_div]

lemma RealBox.fieldCov_eq (B : RealBox ι) (i j : ι) :
    fieldCov B.law i j = ∫ x, x i * x j ∂B.law := by
  simp only [fieldCov, covar, B.centered, mul_zero, sub_zero]

end Debye
