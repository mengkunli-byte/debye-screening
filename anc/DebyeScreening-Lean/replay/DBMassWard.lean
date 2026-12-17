import DBMassZero
import DBMassResolvent

/-! A translation Ward identity. Integrating one unit segment of the
constant vector field avoids a cutoff-dependent differentiability bound. -/
noncomputable section
open MeasureTheory Real Finset
namespace Debye.Mass
open RealBox Grid
variable {n : ℕ}

lemma integrate_direction (v : Heights n) {F G : Heights n → ℝ}
    (hi : Integrable F) (hg : Integrable G) (hc : Continuous G)
    (hd : ∀ x t, HasDerivAt (fun s : ℝ => F (x+s • v)) (G (x+t • v)) t) :
    (∫ x,G x) = 0 := by
  let D (p : ℝ × Heights n) := G (p.2 + p.1 • v)
  let μ := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  have h₁ : Integrable D (μ.prod volume) := by
    apply (integrable_prod_iff (show Continuous D by unfold D;fun_prop).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun t =>
      (measurePreserving_add_right volume (t • v)).integrable_comp_of_integrable hg),?_⟩
    have he (t : ℝ) : (∫ x,‖D (t,x)‖) = ∫ x,‖G x‖ :=
      integral_add_right_eq_self (fun x => ‖G x‖) (t • v)
    simp_rw [he]
    unfold μ
    exact integrable_const _
  have hm (t : ℝ) : (∫ x,D (t,x)) = ∫ x,G x := integral_add_right_eq_self G (t • v)
  have hp (x : Heights n) : (∫ t,D (t,x) ∂μ) = F (x+v)-F x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
      (fun t _ => hd x t) ((show Continuous (fun t : ℝ => G (x+t • v)) by fun_prop).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one,zero_smul,one_smul,add_zero] at h
    exact h
  have he := (integral_prod _ h₁).symm.trans (integral_prod_symm _ h₁)
  simp_rw [hm,hp] at he
  have hh : Integrable (fun x => F (x+v)) :=
    (measurePreserving_add_right volume v).integrable_comp_of_integrable hi
  rw [integral_sub hh hi,integral_add_right_eq_self,sub_self] at he
  simpa [μ,integral_const] using he

def wave (a v x : Heights n) := ∑ i, a i * v i * sin (x i)
def wave' (a v x : Heights n) := ∑ i,a i * (v i)^2 * cos (x i)

def current (B : RealBox (Site n)) (v x : Heights n) :=
  B.weight x * (B.polar v x - wave B.activity v x)
def divergence (B : RealBox (Site n)) (v x : Heights n) :=
  B.weight x * (B.q v - wave' B.activity v x - B.polar v x^2 + wave B.activity v x^2)

lemma phase_deriv (B : RealBox (Site n)) (v x : Heights n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => B.phaseSum (x+s • v)) (-wave B.activity v (x+t • v)) t := by
  unfold phaseSum wave
  rw [←sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  convert (((hasDerivAt_id' t).mul_const (v i)).const_add (x i)).cos.const_mul (B.activity i)
    using 1
  ring

lemma wave_deriv (a v x : Heights n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => wave a v (x+s • v)) (wave' a v (x+t • v)) t := by
  unfold wave wave'
  apply HasDerivAt.fun_sum
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  convert (((hasDerivAt_id' t).mul_const (v i)).const_add (x i)).sin.const_mul (a i*v i)
    using 1
  ring

lemma energy_step (B : RealBox (Site n)) (v x : Heights n) (s : ℝ) :
    B.q (x+s • v)/2 = B.q x/2 + s*B.polar v x + s^2*(B.q v/2) := by
  rw [←polar_diag,polar_add,polar_scale,polar_symm _ _ x,polar_add,polar_scale,
    polar_symm _ (x+s • v) v,polar_add,polar_scale,polar_symm _ x v,polar_diag,polar_diag]
  simp only [smul_eq_mul]
  ring

lemma current_deriv (B : RealBox (Site n)) (v x : Heights n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => current B v (x+s • v)) (divergence B v (x+t • v)) t := by
  have hq : HasDerivAt (fun s : ℝ => B.q (x+s • v)/2) (B.polar v (x+t • v)) t := by
    simp only [energy_step,polar_add,polar_scale,polar_diag,smul_eq_mul]
    convert (((hasDerivAt_id' t).mul_const (B.polar v x)).const_add (B.q x/2)).add
      (((hasDerivAt_id' t).pow 2).mul_const (B.q v/2)) using 1
    ring
  have hp : HasDerivAt (fun s : ℝ => B.polar v (x+s • v)) (B.q v) t := by
    simp only [polar_add,polar_scale,polar_diag,smul_eq_mul]
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (B.q v)).const_add (B.polar v x)
  convert ((phase_deriv B v x t).sub hq).exp.mul (hp.sub (wave_deriv B.activity v x t)) using 1
  · rfl
  simp only [divergence,weight,Pi.sub_apply];ring

end Debye.Mass
