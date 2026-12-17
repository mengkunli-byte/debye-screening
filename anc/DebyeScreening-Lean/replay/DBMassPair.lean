import DBMassPulse
import DBMassHigh
/-! The two-coordinate Ward terms, written so all matrix contractions are
positive combinations.  No sign assumption on the individual sine averages. -/
noncomputable section
open MeasureTheory Real Finset
namespace Debye.Mass
open RealBox Grid
variable {n : ℕ} {d a s t : ℝ}

def pair (μ : Measure (Heights n)) (a : ℝ) (g : ℝ → ℝ) (j k : Site n) :=
  ∫ x,a*g (x j)*(a*g (x k)) ∂μ

lemma pair_int (μ : Measure (Heights n)) [IsFiniteMeasure μ] (a : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ y,|g y| ≤ 1) (j k : Site n) :
    Integrable (fun x => a*g (x j)*(a*g (x k))) μ := by
  apply (integrable_const (|a| * |a|)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards with x
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hb _))
    (mul_le_of_le_one_right (abs_nonneg _) (hb _)) (by positivity) (abs_nonneg _)

lemma phase_pair (μ : Measure (Heights n)) [IsFiniteMeasure μ] (a : ℝ) (j k : Site n) :
    pair μ a cos j k + pair μ a sin j k =
    a^2*(∫ x,cos (fieldSum (Pi.single j 1 - Pi.single k 1) x) ∂μ) := by
  rw [pair,pair,←integral_add (pair_int μ a continuous_cos abs_cos_le_one j k)
    (pair_int μ a continuous_sin abs_sin_le_one j k),←integral_const_mul]
  refine integral_congr_ae (ae_of_all _ ?_)
  intro x
  have he : fieldSum (Pi.single j 1 - Pi.single k 1) x = x j - x k := by
    rw [←one_field j x,←one_field k x]
    simp only [fieldSum,Pi.sub_apply,sub_mul,sum_sub_distrib]
  dsimp only
  rw [he,cos_sub]
  ring

lemma pair_order (hd : 0 < d) (hs : 0 < s) (hst : s ≤ t) (ha : 0 ≤ a)
    (j k : Site n) :
    let μ := (box n d a s .N).law
    let ν := (box n d a t .N).law
    pair μ a sin j k - pair ν a sin j k ≤ pair ν a cos j k - pair μ a cos j k := by
  have h := cos_order hd hs hst (a:=fun _ : Site n => a) (fun _ => ha) le_rfl
    (Pi.single j 1 - Pi.single k 1)
  have := (box n d a s .N).prob (tuned_ground hd hs (fun _ => a))
  have := (box n d a t .N).prob (tuned_ground hd (hs.trans_le hst) (fun _ => a))
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg a)
  simp only [tuned_const] at hh
  rw [←phase_pair,←phase_pair] at hh
  dsimp only
  linarith only [hh]

lemma tag_pair (μ : Measure (Heights n)) [IsFiniteMeasure μ] (a : ℝ)
    (w : Heights n) (j : Site n) :
    tag μ a w j = ∑ k,w k * pair μ a cos j k := by
  have he (x : Heights n) : a*cos (x j)*(meter a w).phaseSum x =
      ∑ k, w k * (a*cos (x j)*(a*cos (x k))) := by
    simp only [meter,tuned,phaseSum,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl (fun k _ => by ring)
  unfold tag
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => (pair_int μ a continuous_cos abs_cos_le_one j k).const_mul (w k))]
  exact sum_congr rfl (fun k _ => integral_const_mul _ _)

lemma wave_pair (μ : Measure (Heights n)) [IsFiniteMeasure μ] (a : ℝ) (v : Heights n) :
    (∫ x,wave (fun _ => a) v x ^2 ∂μ) = ∑ j,∑ k, v j*v k * pair μ a sin j k := by
  let f (j k : Site n) (x : Heights n) := v j*v k*(a*sin (x j)*(a*sin (x k)))
  have hi (j k : Site n) (_ : k ∈ univ) : Integrable (f j k) μ :=
    (pair_int μ a continuous_sin abs_sin_le_one j k).const_mul _
  have he (x : Heights n) : wave (fun _ => a) v x ^2 = ∑ j,∑ k,f j k x := by
    rw [wave,sq,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    exact sum_congr rfl (fun k _ => by unfold f;ring)
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (hi j))]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (hi j)]
  exact sum_congr rfl (fun k _ => integral_const_mul _ _)

lemma prime_spot (μ : Measure (Heights n)) [IsFiniteMeasure μ] (a : ℝ) (v : Heights n) :
    (∫ x,wave' (fun _ => a) v x ∂μ) = ∑ j,(v j)^2 * spot μ a j := by
  have he (x : Heights n) : wave' (fun _ => a) v x = ∑ j,(v j)^2 * (a*cos (x j)) :=
    sum_congr rfl (fun j _ => by ring)
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (spot_int μ a j).const_mul ((v j)^2))]
  exact sum_congr rfl (fun j _ => integral_const_mul _ _)

end Debye.Mass

