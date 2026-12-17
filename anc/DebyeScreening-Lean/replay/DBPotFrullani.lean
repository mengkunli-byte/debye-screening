import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
/-! # The logarithmic term of the square lattice potential kernel
Compute the real part of a complex Frullani integral by integrating along
the segment from 1 to 1+z. No choice of a complex logarithm occurs. -/
open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Debye.Pot

def ray (z : ℂ) (t s : ℝ) := z * Complex.exp (-(1+z*s)*t)
def path (z : ℂ) (s : ℝ) := 1+z*s

lemma path_re {z : ℂ} (hz : 0 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) :
    1 ≤ (path z s).re := by
  simp [path]
  exact mul_nonneg hz hs

lemma ray_int {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (Function.uncurry (ray z))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) := by
  apply (((integrableOn_exp_neg_Ioi 0).integrable.comp_fst
    (volume.restrict (Ioc (0:ℝ) 1))).const_mul ‖z‖).mono'
  · exact (show Continuous (Function.uncurry (ray z)) by
      unfold Function.uncurry ray; fun_prop).aestronglyMeasurable
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with y hy
    rcases hy with ⟨hy,hy'⟩
    change ‖z * Complex.exp (-(path z y.2)*y.1)‖ ≤ ‖z‖ * exp (-y.1)
    rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.neg_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
    rw [Real.exp_le_exp]
    have hs : 0 ≤ y.2 := (mem_Ioc.mp hy').1.le
    have ht : 0 < y.1 := mem_Ioi.mp hy
    nlinarith [path_re hz hs]

lemma inner_ray (z : ℂ) (t : ℝ) (ht : 0 < t) :
    (∫ s in Ioc (0:ℝ) 1, ray z t s) =
      (Complex.exp (-(t:ℂ)) - Complex.exp (-(1+z)*(t:ℂ))) / t := by
  by_cases hz : z=0
  · simp [hz,ray]
  have h : ∀s:ℝ, ray z t s = z*Complex.exp (-(t:ℂ)) * Complex.exp ((-z*t)*s) := by
    intro s
    rw [ray,mul_assoc,← Complex.exp_add]
    congr 2
    ring
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp_rw [h]
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const_mul,
    integral_exp_mul_complex (mul_ne_zero (neg_ne_zero.mpr hz) ht')]
  simp only [Complex.ofReal_zero,Complex.ofReal_one,mul_zero,mul_one,Complex.exp_zero]
  rw [show -(1+z)*(t:ℂ) = -t + -z*t by ring,Complex.exp_add]
  field_simp
  ring

lemma outer_ray {z : ℂ} (hz : 0 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in Ioi (0:ℝ), ray z t s) = z / path z s := by
  have hh : (-path z s).re < 0 := by rw [Complex.neg_re]; linarith [path_re hz hs]
  unfold ray
  unfold path at hh
  rw [integral_const_mul,integral_exp_mul_complex_Ioi hh]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq,one_div,← div_eq_mul_inv]
  rfl

lemma log_path {z : ℂ} (hz : 0 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun s => Real.log ((1+z.re*s)^2+(z.im*s)^2)/2)
      (z/path z s).re s := by
  have ha : 0 < 1+z.re*s := by positivity
  have he : (1+z.re*s)^2+(z.im*s)^2 ≠ 0 := by positivity
  have hr := ((((hasDerivAt_id' s).const_mul z.re).const_add 1).pow 2).add
    (((hasDerivAt_id' s).const_mul z.im).pow 2)
  convert ((hr.log he).div_const (2:ℝ)) using 1
  simp [Complex.div_re,Complex.normSq_apply,path]
  ring

lemma half_log {z : ℂ} (hz : 0 ≤ z.re) :
    (∫ s in Ioc (0:ℝ) 1, (z/path z s).re) =
      Real.log ((1+z.re)^2+z.im^2)/2 := by
  have hn (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : 0 ≤ s :=
    (uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1) ▸ hs : s ∈ Icc (0:ℝ) 1).1
  have hu : ContinuousOn (fun s => (z/path z s).re) (uIcc (0:ℝ) 1) := by
    refine Complex.continuous_re.comp_continuousOn (continuousOn_const.div
      (show ContinuousOn (path z) (uIcc (0:ℝ) 1) by unfold path; fun_prop) ?_)
    intro s hs hh
    have hp := path_re hz (hn s hs)
    rw [hh,Complex.zero_re] at hp
    linarith
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => log_path hz (hn s hs))
      hu.intervalIntegrable]
  simp

def model (a b t : ℝ) := (exp (-t)-exp (-(1+b)*t)*cos (a*t))/t

lemma model_eq (a b t : ℝ) (ht : 0 < t) :
    model a b t = (∫ s in Ioc (0:ℝ) 1, ray ⟨b,a⟩ t s).re := by
  rw [inner_ray _ _ ht, Complex.div_ofReal_re,Complex.sub_re,Complex.exp_re,
    Complex.exp_re]
  simp [model]

lemma model_tame (a b : ℝ) (hb : 0 ≤ b) :
    IntegrableOn (model a b) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), model a b t) = Real.log ((1+b)^2+a^2)/2 := by
  let z : ℂ := ⟨b,a⟩
  have hz : 0 ≤ z.re := hb
  have hi := (ray_int hz).integral_prod_left
  have hi' := (ray_int hz).integral_prod_right
  have hm : model a b =ᵐ[volume.restrict (Ioi 0)] (fun t =>
      RCLike.re (∫ s in Ioc (0:ℝ) 1, ray z t s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact model_eq a b t ht
  refine ⟨hi.re.congr hm.symm,?_⟩
  simp only [Function.uncurry_apply_pair] at hi hi'
  rw [integral_congr_ae hm,integral_re hi]
  rw [integral_integral_swap (ray_int hz),← integral_re hi']
  exact (setIntegral_congr_fun measurableSet_Ioc
    (fun s hs => congrArg (fun u : ℂ => RCLike.re u) (outer_ray hz hs.1.le))).trans
    (half_log hz)

end Debye.Pot
