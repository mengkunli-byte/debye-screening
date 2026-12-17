import DBMassWard
import DBRatioDummy

/-! Integration by parts for the activated and bare field, including
the signed, non-diagonal polarity identity. -/
noncomputable section
open MeasureTheory Real Finset
namespace Debye.Mass
open RealBox Grid
variable {n : ℕ} (B : RealBox (Site n))

lemma dual_mem (hg : B.Grounded) (f : Module.Dual ℝ (Heights n)) :
    MemLp f 2 B.law := by
  let u (i : Site n) := f ((Pi.basisFun ℝ (Site n)) i)
  have he : ⇑f = fieldSum u := by
    ext x
    have hh := congrArg f ((Pi.basisFun ℝ (Site n)).sum_repr x)
    simpa [fieldSum,u,mul_comm] using hh.symm
  rw [he]
  exact fieldSum_mem u (B.coord_L2 hg)

lemma polar_mem (hg : B.Grounded) (v : Heights n) : MemLp (B.polar v) 2 B.law :=
  dual_mem B hg (B.action v)

lemma wave_mem (hg : B.Grounded) (v : Heights n) : MemLp (wave B.activity v) 2 B.law := by
  have := B.prob hg
  refine MemLp.of_bound (show Continuous (wave B.activity v) by unfold wave; fun_prop).aestronglyMeasurable
    (∑ i, |B.activity i*v i|) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,wave]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

lemma wave'_int (hg : B.Grounded) (v : Heights n) : Integrable (wave' B.activity v) B.law := by
  have := B.prob hg
  refine (integrable_const (∑ i, |B.activity i*v i^2|)).mono'
    (show Continuous (wave' B.activity v) by unfold wave'; fun_prop).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,wave']
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem ward (hg : B.Grounded) (v : Heights n) :
    (∫ x,B.polar v x^2 ∂B.law) = B.q v - (∫ x,wave' B.activity v x ∂B.law) +
      ∫ x,wave B.activity v x^2 ∂B.law := by
  have := B.prob hg
  have i₁ := (polar_mem B hg v).integrable_sq
  have i₂ := (wave_mem B hg v).integrable_sq
  have i₃ := wave'_int B hg v
  have i₄ : Integrable (fun x => B.q v - wave' B.activity v x) B.law := (integrable_const (μ:=B.law) (B.q v)).sub i₃
  have i₅ : Integrable (fun x => B.q v - wave' B.activity v x - B.polar v x^2) B.law := i₄.sub i₁
  have h : Integrable (current B v) := B.law_weight_int hg
    (((polar_mem B hg v).sub (wave_mem B hg v)).integrable (by norm_num))
  have h' : Integrable (divergence B v) := B.law_weight_int hg (i₅.add i₂)
  have he := integrate_direction v h h' (by
    unfold divergence wave wave' polar
    have := B.weight_cont
    fun_prop) (current_deriv B v)
  have hz : (∫ x,B.q v - wave' B.activity v x - B.polar v x^2 + wave B.activity v x^2 ∂B.law)
      = 0 := by
    rw [B.eval,show (∫ x,B.weight x * (B.q v - wave' B.activity v x - B.polar v x^2 +
      wave B.activity v x^2)) = 0 from he,zero_div]
  rw [integral_add i₅ i₂,integral_sub i₄ i₁,integral_sub (integrable_const _) i₃,
    integral_const,probReal_univ,one_smul] at hz
  linarith only [hz]

lemma bilinear (hg : B.Grounded) (ha : ∀ i, B.activity i = 0) (v : Heights n)
    (f : Module.Dual ℝ (Heights n)) :
    (∫ x,f x * B.polar v x ∂B.law) = f v := by
  let g := B.action v
  have eg : B.solve g = v := (B.action_bijective hg).1 (B.action_solve hg g)
  have eh : B.solve (f+g) = B.solve f + v := by
    apply (B.action_bijective hg).1
    rw [map_add,B.action_solve hg,B.action_solve hg]
  have ek : g (B.solve f) = f v := by
    unfold g
    rw [action_apply, B.polar_symm, B.polar_solve hg]
  have hQ : B.dualVar (f+g) = B.dualVar f + 2*f v + B.dualVar g := by
    simp only [dualVar,eh,eg,LinearMap.add_apply,map_add,ek]
    ring
  have hi := dual_mem B hg f
  have hj := dual_mem B hg g
  have he (x : Heights n) : (f+g) x ^2 = f x^2 + 2*(f x * B.polar v x) + g x^2 := by
    rw [LinearMap.add_apply,show g x = B.polar v x from rfl];ring
  have hk := Pins.normal_variance hg ha (f+g)
  simp_rw [he] at hk
  have hl : Integrable (fun x => f x * B.polar v x) B.law := hi.integrable_mul hj
  have hll : Integrable (fun x => f x^2 + 2*(f x * B.polar v x)) B.law := hi.integrable_sq.add (hl.const_mul 2)
  rw [integral_add hll hj.integrable_sq,
    integral_add hi.integrable_sq (hl.const_mul _),integral_const_mul,
    Pins.normal_variance hg ha f,Pins.normal_variance hg ha g,hQ] at hk
  linarith only [hk]

end Debye.Mass
#print axioms Debye.Mass.ward
