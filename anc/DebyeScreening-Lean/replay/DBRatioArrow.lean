import DBRatioWave
open MeasureTheory Finset
noncomputable section
namespace Debye.Onsager

lemma two_interpolate {d q u v : ℝ} (hd : 0 < d) (hq : d < q) (h : 1+d ≤ q+q)
    (hu : 1 ≤ u) (hv : 0 ≤ v) :
    u * v^(d/q) ≤ (u^q)^2 + u^q * v := by
  have hp := hd.trans hq
  have hu' := zero_lt_one.trans_le hu
  have ha := (div_lt_one hp).mpr hq
  have hb := div_pos hd hp
  have hg := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ha.le)
    hb.le (show 0 ≤ (u^q)^2 by positivity) (show 0 ≤ u^q*v by positivity) (by ring)
  rw [← Real.rpow_two,← Real.rpow_mul hu'.le,← Real.rpow_mul hu'.le,
    Real.mul_rpow (Real.rpow_nonneg hu'.le _) hv,← Real.rpow_mul hu'.le,
    ← mul_assoc,← Real.rpow_add hu'] at hg
  rw [Real.rpow_mul hu'.le q 2,Real.rpow_two] at hg
  have he : 1 ≤ q*2*(1-d/q)+q*(d/q) := by field_simp; nlinarith
  exact (mul_le_mul_of_nonneg_right
    ((Real.rpow_one u).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hu he))
      (by positivity)).trans (hg.trans (add_le_add
      (mul_le_of_le_one_left (by positivity) (by linarith)) (mul_le_of_le_one_left
      (by positivity) ha.le)))

lemma pair_scalar {a b x y r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (_hr : 0 ≤ r) :
    (x*y)^2 + x*y*((a+r)*(r+b)) ≤
    (x^2+a*x)*(y^2+b*y) + (x^2+a*x)*r^2 + (y^2+b*y)*r^2 := by
  have h (u v : ℝ) : u*v ≤ u^2+v^2 := by
    linarith only [sq_nonneg (u-v),sq_nonneg (u+v)]
  linarith only [mul_le_mul_of_nonneg_left (h y r) (mul_nonneg ha hx),
    mul_le_mul_of_nonneg_left (h x r) (mul_nonneg hb hy),
    mul_le_mul_of_nonneg_right (h x y) (sq_nonneg r)]

variable {X : Type} [Fintype X] {B p : X → ℝ} {K : X → X → ℝ} {C : ℝ}

lemma Rows.pair_total (r : Rows p B K C) (f : X → ℝ) (hf : ∀ x,0 ≤ f x)
    (hb : ∑ x,p x * f x ≤ 2*C) :
    (∑ i,∑ j, p i*p j*(f i*f j + f i*K i j^2 + f j*K i j^2)) ≤ 8*C^2 := by
  have h1 : (∑ i,∑ j, p i*p j*(f i*f j)) ≤ (2*C)^2 := by
    simp only [mul_mul_mul_comm (p _) (p _) (f _) (f _),← mul_sum,← sum_mul,←sq]
    exact pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg (r.nn _) (hf _)) hb 2
  have h2 : (∑ i,∑ j,p i*p j*(f i*K i j^2)) ≤ 2*C*C := by
    simp only [mul_mul_mul_comm (p _) (p _) (f _) (_^2),← mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_right hb r.Cnn)
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (r.boundK i) (mul_nonneg (r.nn _) (hf _))
  have h3 : (∑ i,∑ j,p i*p j*(f j*K i j^2)) ≤ 2*C*C := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h2
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [r.Ksym j i,mul_comm (p j)]
  simp only [mul_add,sum_add_distrib]
  linarith only [h1,h2,h3]

lemma Rows.pair_weighted (r : Rows p B K C) (v : X) (W : X → ℝ)
    {d q : ℝ} (hd : 0 < d) (hq : d < q) (h : 1+d ≤ q+q)
    (hw : ∀ i,1 ≤ W i) (he : ∀ i,W i^q = K v i) :
    (∑ i,∑ j,p i*p j*((W i*W j)*((B i+K i j)*(K i j+B j))^(d/q))) ≤ 8*C^2 := by
  have hb (i) := zero_le_one.trans (r.Bge i)
  have hn (i) := zero_le_one.trans (hw i)
  apply le_trans _ (r.pair_total (fun i => K v i^2+B i*K v i)
    (fun i => add_nonneg (sq_nonneg _) (mul_nonneg (hb i) (r.Knn _ _))) (by
      simp only [mul_add,sum_add_distrib,two_mul]
      exact add_le_add (r.boundK v) (r.cross v)))
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (r.nn _) (r.nn _))
  apply (two_interpolate hd hq h (one_le_mul_of_one_le_of_one_le (hw i) (hw j))
    (mul_nonneg (add_nonneg (hb _) (r.Knn _ _)) (add_nonneg (r.Knn _ _) (hb _)))).trans
  rw [Real.mul_rpow (hn i) (hn j),he,he]
  exact pair_scalar (hb _) (hb _) (r.Knn _ _) (r.Knn _ _) (r.Knn _ _)

end Debye.Onsager
