import DBRatioJointAssoc

/-! # Monotone version of a site two-point function

On each open-bond cut component, the sign flip preserves both the
joint density and arbitrary radial tests. On connected vertices the
product is almost surely nonnegative, including coordinates at zero.
-/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι)
    (i j : ι) (S : Finset (ι × ι))

def contact : Prop := ∀ I : ι → Prop, Stable S I → I i → I j

omit [Fintype ι] in
lemma contact_sign {x : ι → ℝ} (hs : B.bondProb S x ≠ 0) (hc : contact i j S) :
    0 ≤ x i * x j := by
  have hp (e : ι × ι) (h : e ∈ S) : 0 < x e.1*x e.2 := by
    by_contra! hn
    apply hs
    unfold bondProb
    rw [prod_eq_zero h (show 1-Real.exp (B.shutLog x e)=0 by
      simp [shutLog,abs_of_nonpos hn]),zero_mul]
  have ha : Stable S (fun k => 0 < x k) := by
    intro e he
    rcases (mul_pos_iff.mp (hp e he)) with hh|hh
    · exact iff_of_true hh.1 hh.2
    · exact iff_of_false hh.1.not_gt hh.2.not_gt
  have hb : Stable S (fun k => x k < 0) := by
    intro e he
    rcases (mul_pos_iff.mp (hp e he)) with hh|hh
    · exact iff_of_false hh.1.not_gt hh.2.not_gt
    · exact iff_of_true hh.1 hh.2
  rcases lt_trichotomy 0 (x i) with h|h|h
  · exact mul_nonneg h.le (hc _ ha h).le
  · rw [←h,zero_mul]
  · exact mul_nonneg_of_nonpos_of_nonpos h.le (hc _ hb h).le

def observable (ω : Mark ι) :=
  max (ω.1 i) 0 * max (ω.1 j) 0 * hit {s | contact i j s} ω.2

omit [Fintype ι] in
lemma observable_inc : Monotone (observable i j) := by
  have ht : Rising {s | contact i j s} := by
    intro s t hst hx I hI
    exact hx I (fun e he => hI e (hst he))
  intro x y h
  exact mul_le_mul (mul_le_mul (max_le_max (h.1 i) le_rfl) (max_le_max (h.1 j) le_rfl)
    (le_max_right _ _) (le_max_right _ _)) (ht.mono h.2) (hit_pos _ _)
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))

lemma observable_meas : Measurable (observable i j) := by
  have ht : Measurable (hit {s | contact i j s}) := measurable_of_countable _
  exact ((((measurable_pi_apply i).comp measurable_fst).max measurable_const).mul
    (((measurable_pi_apply j).comp measurable_fst).max measurable_const)).mul
      (ht.comp measurable_snd)

omit [Fintype ι] in
lemma observable_formula (x : ι → ℝ) :
    observable i j (radialMark (x,S)) = |x i * x j| * hit {s | contact i j s} S := by
  change max |x i| 0 * max |x j| 0 * _ = _
  rw [abs_mul,max_eq_left (abs_nonneg (x i)),max_eq_left (abs_nonneg (x j))]
  rfl

lemma observable_int (h : B.Grounded) : Integrable (observable i j) B.absolute := by
  rw [absolute,integrable_map_measure (observable_meas i j).aestronglyMeasurable
    radialMark_meas.aemeasurable]
  have ht : Integrable (fun ω : Mark ι => ω.1 i * ω.1 j) B.marked := by
    have hi := (B.coord_L2 h i).integrable_mul (B.coord_L2 h j)
    rw [← B.marked_fst h] at hi
    exact hi.comp_measurable measurable_fst
  apply ht.mono ((observable_meas i j).comp radialMark_meas).aestronglyMeasurable
  filter_upwards with ω
  rcases ω with ⟨x,s⟩
  rw [Function.comp_apply,observable_formula]
  by_cases hh : contact i j s <;> simp [hit,hh]
  positivity

lemma weighted_zero (h : B.Grounded) (hs : S ∈ B.bonds.powerset) (hc : ¬contact i j S)
    (L : (ι → ℝ) → ℝ)
    (hi : Integrable (fun x => B.bondProb S x * (x i * x j * L |x|)) B.law) :
    (∫ x, B.bondProb S x * (x i * x j * L |x|) ∂B.law) = 0 := by
  unfold contact at hc
  push Not at hc
  obtain ⟨I,hI,h₁,h₂⟩ := hc
  let F (x : ι → ℝ) := B.weight x * (B.bondProb S x * (x i * x j * L |x|))
  have hF : Integrable F := B.law_weight_int h hi
  have hv (u : InPatch I) (z : Exterior I) : F (join I (-u) z) = - F (join I u z) := by
    have he : |join I (-u) z| = |join I u z| := by
      funext k
      change |join I (-u) z k| = |join I u z k|
      by_cases hk : I k <;> simp [join_at,hk]
    unfold F
    rw [← mul_assoc, ← mul_assoc (B.weight (join I u z)),
      B.bond_invariant S I (mem_powerset.mp hs) hI,he]
    simp only [join_at,h₁,h₂,↓reduceDIte,Pi.neg_apply,neg_mul,mul_neg]
  have hz (z : Exterior I) : (∫ u, F (join I u z)) = 0 := by
    have ht := integral_neg_eq_self (fun u => F (join I u z)) volume
    simp only [hv,integral_neg] at ht
    linarith
  rw [B.eval]
  change (∫ x, F x) / B.Z = 0
  simp only [split_integral I F hF,hz,integral_zero,zero_div]

end Debye.RealBox
