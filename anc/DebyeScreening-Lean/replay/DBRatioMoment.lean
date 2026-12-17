import DBRatioConnect
import DBRatioAverage

/-! The connection estimate loses only the square root of the actual
probability.  All fourth moments in this statement are ordinary real
integrals; their finiteness follows here from groundedness alone. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι) (a b : ι → ℝ)

lemma fourth_int (h : B.Grounded) :
    Integrable (fun x => (fieldSum a x)^4) B.law := by
  have hp : 0 ≤ fun x => B.weight x / B.Z :=
    fun _ => div_nonneg (B.weight_pos _).le (B.Z_pos h).le
  apply (densityLaw_int hp (B.weight_cont.aemeasurable.div_const B.Z) _).mpr
  simp only [div_mul_eq_mul_div]
  refine Integrable.div_const ?_ _
  obtain ⟨c,hc,hdom⟩ := B.dominated_weight h
  have ha : 0 < c/4 := by positivity
  apply ((integrable_radial (ι:=ι) (c:=c/2) (by positivity)).const_mul
    (Real.exp B.budget * (sqnorm a)^2 / (c/4)^2)).mono'
  · apply Continuous.aestronglyMeasurable
    apply B.weight_cont.mul
    unfold fieldSum
    fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (B.weight_pos x).le (by positivity))]
  have ht : (c/4) * (fieldSum a x)^2 ≤ sqnorm a * Real.exp ((c/4)*sqnorm x) := by
    have hb : (fieldSum a x)^2 ≤ sqnorm a * sqnorm x :=
      Finset.sum_mul_sq_le_sq_mul_sq univ a x
    refine (mul_le_mul_of_nonneg_left hb ha.le).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (sqnorm_nonneg _)
    linarith only [Real.add_one_le_exp ((c/4)*sqnorm x)]
  have ht' := pow_le_pow_left₀ (mul_nonneg ha.le (sq_nonneg _)) ht 2
  rw [mul_pow,mul_pow,← pow_mul,show 2*2 = (4:ℕ) by rfl, sq (Real.exp _),←Real.exp_add] at ht'
  refine (mul_le_mul_of_nonneg_right (hdom x) (by positivity : 0 ≤ (fieldSum a x)^4)).trans ?_
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  have he := mul_le_mul_of_nonneg_left ht'
    (mul_nonneg (Real.exp_pos B.budget).le (Real.exp_pos (-c*sqnorm x)).le)
  rw [mul_left_comm]
  refine he.trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add,
    show -c*sqnorm x + (c/4*sqnorm x + c/4*sqnorm x) = -(c/2)*sqnorm x by ring]
  field_simp

def fourth := ∫ x, (fieldSum a x)^4 ∂B.law

private lemma quadratic (c x y K t : ℝ) (hc : 0 ≤ c) (hd : c ≤ 1) :
    2*K*t*(c*(x*y)) ≤ K^2*c + t^2/2*(x^4+y^4) := by
  have h1 := mul_nonneg hc (sq_nonneg (K-t*x*y))
  have h2 := mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (t*x*y))
  have h3 := sq_nonneg (t*(x^2-y^2))
  linarith only [h1,h2,h3]

theorem cluster_bound (h : B.Grounded) {K t : ℝ} (hp : 0 < K) (ht : 0 < t)
    (hF : B.fourth a ≤ K^2) (hG : B.fourth b ≤ K^2)
    (hc : B.probConnect a b ≤ t^2) :
    covar B.law (fieldSum a) (fieldSum b) ≤ K*t := by
  have := B.prob h
  let U (x : ι → ℝ) := B.cprob a b x * (fieldSum a x * fieldSum b x)
  have hi : Integrable U B.law := by
    unfold U cprob
    simp only [sum_mul]
    exact integrable_finsetSum _ fun s hs => B.edge_int a b s h (mem_filter.mp hs).1
  have h1 := (B.cprob_int a b h).const_mul (K^2)
  have h2 := ((B.fourth_int a h).add (B.fourth_int b h)).const_mul (t^2/2)
  have hr := integral_mono ((hi.const_mul (2*K*t))) (h1.add h2)
    (fun x => quadratic _ _ _ _ _ (B.cprob_nonneg a b h x) (B.cprob_le a b h x))
  simp only [Pi.add_apply] at hr h2
  rw [integral_const_mul, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_add (B.fourth_int a h) (B.fourth_int b h)] at hr
  rw [B.connection a b h]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*K*t)
  exact (hr.trans (add_le_add (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add hF hG) (by positivity : 0 ≤ t^2/2)))).trans_eq (by ring)

end Debye.RealBox
