import DBRatioBondLaw

/-! On configurations with no open crossing, the two field products
cancel exactly by a sign flip of the union of the left components.
This proves the needed part of the sign representation without first
constructing the regular conditional law of the component signs. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι)
    (a b : ι → ℝ) (S : Finset (ι × ι))

def connected : Prop :=
  ¬ ∃ I : ι → Prop, Stable S I ∧ (∀ i, ¬ I i → a i = 0) ∧ (∀ i, I i → b i = 0)

def cprob (x : ι → ℝ) :=
  ∑ S ∈ B.bonds.powerset.filter (connected a b), B.bondProb S x

def probConnect := ∫ x, B.cprob a b x ∂B.law

omit [Fintype ι] in
lemma cprob_nonneg (h : B.Grounded) (x : ι → ℝ) : 0 ≤ B.cprob a b x :=
  sum_nonneg fun _ _ => B.bondProb_pos _ h _

omit [Fintype ι] in
lemma cprob_le (h : B.Grounded) (x : ι → ℝ) : B.cprob a b x ≤ 1 := by
  rw [← B.bondProd x]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun s _ _ => B.bondProb_pos s h x

omit [Fintype ι] in
lemma cprob_cont : Continuous (B.cprob a b) :=
  continuous_finsetSum _ (fun _ _ => B.bondProb_cont _)

lemma probConnect_nonneg (h : B.Grounded) : 0 ≤ B.probConnect a b :=
  integral_nonneg (B.cprob_nonneg a b h)

lemma cprob_int (h : B.Grounded) : Integrable (B.cprob a b) B.law := by
  have := B.prob h
  apply (integrable_const (1 : ℝ)).mono' (B.cprob_cont a b).aestronglyMeasurable
  filter_upwards with x
  simpa only [Real.norm_eq_abs,abs_of_nonneg (B.cprob_nonneg a b h x)] using B.cprob_le a b h x

lemma edge_int (h : B.Grounded) (hs : S ∈ B.bonds.powerset) :
    Integrable (fun x => B.bondProb S x * (fieldSum a x * fieldSum b x)) B.law := by
  have := B.prob h
  have hi := (fieldSum_mem a (B.coord_L2 h)).integrable_mul (fieldSum_mem b (B.coord_L2 h))
  apply hi.mono ((B.bondProb_cont S).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul, Real.norm_eq_abs (B.bondProb _ _), abs_of_nonneg (B.bondProb_pos S h x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (B.bondProb_le S h hs x)

lemma edge_zero (h : B.Grounded) (hs : S ∈ B.bonds.powerset) (hc : ¬connected a b S) :
    (∫ x, B.bondProb S x * (fieldSum a x * fieldSum b x) ∂B.law) = 0 := by
  obtain ⟨I,hI,ha,hb⟩ := not_not.mp hc
  let F (x : ι → ℝ) := B.weight x * (B.bondProb S x * (fieldSum a x * fieldSum b x))
  have hi : Integrable F := B.law_weight_int h (B.edge_int a b S h hs)
  have hv (u : InPatch I) (z : Exterior I) : F (join I (-u) z) = - F (join I u z) := by
    have h1 : fieldSum a (join I (-u) z) = - fieldSum a (join I u z) := by
      rw [fieldSum, fieldSum, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      by_cases H : I i <;> simp [join_at,H,ha]
    have h2 : fieldSum b (join I (-u) z) = fieldSum b (join I u z) := by
      apply sum_congr rfl
      intro i _
      by_cases H : I i <;> simp [join_at,H,hb]
    unfold F
    rw [h1,h2, ← mul_assoc, ← mul_assoc (B.weight _),
      B.bond_invariant S I (mem_powerset.mp hs) hI,neg_mul,mul_neg]
  have hz (z : Exterior I) : (∫ u, F (join I u z)) = 0 := by
    have ht := integral_neg_eq_self (fun u => F (join I u z)) volume
    simp only [hv,integral_neg] at ht
    linarith
  rw [B.eval]
  change (∫ x, F x) / B.Z = 0
  simp only [split_integral I F hi,hz,integral_zero,zero_div]

lemma fieldSum_center (a : ι → ℝ) (h : B.Grounded) :
    (∫ x, fieldSum a x ∂B.law) = 0 := by
  have := B.prob h
  rw [show fieldSum a = fun x => ∑ i,a i*x i from rfl,
    integral_finsetSum _ (fun i _ => ((B.coord_L2 h i).const_mul (a i)).integrable (by norm_num))]
  simp only [integral_const_mul,B.centered,mul_zero,sum_const_zero]

theorem connection (h : B.Grounded) :
    covar B.law (fieldSum a) (fieldSum b) =
      ∫ x, B.cprob a b x * (fieldSum a x * fieldSum b x) ∂B.law := by
  rw [covar, B.fieldSum_center _ h, zero_mul, sub_zero]
  have h1 (x : ι → ℝ) : fieldSum a x * fieldSum b x =
      ∑ S ∈ B.bonds.powerset, B.bondProb S x * (fieldSum a x * fieldSum b x) := by
    rw [← sum_mul,B.bondProd,one_mul]
  conv_lhs => arg 2; ext x; rw [h1 x]
  simp only [cprob,sum_mul]
  rw [integral_finsetSum _ (fun s hs => B.edge_int a b s h hs),integral_finsetSum _
    (fun s hs => B.edge_int a b s h (mem_filter.mp hs).1)]
  exact (sum_subset (filter_subset _ _) fun s hs hns =>
    B.edge_zero a b s h hs (fun h' => hns (mem_filter.mpr ⟨hs,h'⟩))).symm

end Debye.RealBox
