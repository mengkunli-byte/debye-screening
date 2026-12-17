import DBAnglePositive

/-! Small negative local tilts, with a single uniform insertion budget
for every sufficiently large vessel. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Debye.Angular
open Marks Debye.Insert
variable {k : ℕ} {μ ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def envelope (w : Fin k → Weight) (v : Weight) (x : Sample) :=
  Real.exp (1 * totalMark w x + 3 * absoluteMark v x)

lemma insert_bound (s : Fin k → Bool) (w : Fin k → Weight) (v : Weight) (x : Sample × Sample) :
    budget (Debye.Insert.diff (obs s w) x) (total (single v) x) ≤
      2 * (envelope w v x.1 * envelope w v x.2) := by
  let t := totalMark w x.1 + totalMark w x.2
  let u := absoluteMark v x.1 + absoluteMark v x.2
  have ha : |Debye.Insert.diff (obs s w) x| ≤ 2*Real.exp t := by
    have h₁ : |obs s w x.1| ≤ Real.exp t := (Complex.abs_re_le_norm _).trans
      ((vertexProd_abs s w _).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (totalMark_nonneg ..))))
    have h₂ : |obs s w x.2| ≤ Real.exp t := (Complex.abs_re_le_norm _).trans
      ((vertexProd_abs s w _).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (totalMark_nonneg ..))))
    exact (abs_sub ..).trans (by linarith)
  have hb : |total (single v) x| ≤ u :=
    (abs_add_le ..).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))
  have he : (total (single v) x)^2 ≤ Real.exp (2*u) := by
    rw [←sq_abs,two_mul,Real.exp_add,←pow_two]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb.trans (by linarith [Real.add_one_le_exp u])) 2
  refine (mul_le_mul (mul_le_mul ha he (sq_nonneg _) (by positivity))
    (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [mul_assoc,mul_assoc,←Real.exp_add,←Real.exp_add,envelope,envelope,←Real.exp_add]
  unfold t u
  congr 2
  ring

lemma insert_budget (s : Fin k → Bool) (w : Fin k → Weight) (v : Weight)
    (hx : Integrable (envelope w v) μ) (hy : Integrable (envelope w v) ν) :
    Integrable (fun x => budget (Debye.Insert.diff (obs s w) x) (total (single v) x)) (μ.prod ν) ∧
    (∫ x,budget (Debye.Insert.diff (obs s w) x) (total (single v) x) ∂μ.prod ν) ≤
      2 * ((∫ a,envelope w v a ∂μ)*(∫ a,envelope w v a ∂ν)) := by
  have hf : Measurable (Debye.Insert.diff (obs s w)) :=
    ((marks_meas s w).comp measurable_fst).sub ((marks_meas s w).comp measurable_snd)
  have hv : Measurable (single v) :=
    Complex.continuous_re.measurable.comp ((measurable_pi_apply v).comp measurable_snd)
  have hg : Measurable (total (single v)) :=
    (hv.comp measurable_fst).add (hv.comp measurable_snd)
  have hm : Measurable (fun x => budget (Debye.Insert.diff (obs s w) x) (total (single v) x)) :=
    ((continuous_abs.measurable.comp hf).mul (hg.pow_const 2)).mul
      (continuous_abs.measurable.comp hg).exp
  have hu := (hx.mul_prod hy).const_mul 2
  have hk := hu.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold budget; positivity)];exact insert_bound s w v x)
  refine ⟨hk,(integral_mono hk hu (insert_bound s w v)).trans_eq ?_⟩
  rw [integral_const_mul,integral_prod_mul]

lemma insert_nonneg (s : Fin k → Bool) (w : Fin k → Weight) (v : Weight)
    (hx : HasVertexExp μ) (hy : HasVertexExp ν) (t : ℝ)
    (h : mean s w (ν.tilted (perturbVertex (-t) v)) ≤ mean s w (μ.tilted (perturbVertex (-t) v))) :
    Integrable (fun x => Debye.Insert.diff (obs s w) x * Real.exp (-t*total (single v) x)) (μ.prod ν) ∧
      0 ≤ ∫ x,Debye.Insert.diff (obs s w) x * Real.exp (-t*total (single v) x) ∂μ.prod ν := by
  let g := perturbVertex (-t) v
  let E (a : Sample) := Real.exp (g a)
  let H (a : Sample) := obs s w a * E a
  have hi {ρ : Law} [IsProbabilityMeasure ρ] (hρ : HasVertexExp ρ) : Integrable H ρ := by
    have hE := hρ.int_exp (-t) v
    have := isProbabilityMeasure_tilted hE
    have hm : Integrable (obs s w) (ρ.tilted (perturbVertex (-t) v)) :=
      ((hρ.tilt (-t) v).moment s w).re
    rw [integrable_tilted_iff hE] at hm
    simpa only [H,E,g,smul_eq_mul,mul_comm] using hm
  have ex : Integrable E μ := hx.int_exp (-t) v
  have ey : Integrable E ν := hy.int_exp (-t) v
  have hid : (fun x => Debye.Insert.diff (obs s w) x * Real.exp (-t*total (single v) x)) =
      fun x => H x.1*E x.2 - E x.1*H x.2 := by
    ext x
    simp only [Debye.Insert.diff,total,mul_add,Real.exp_add,H,E,g,perturbVertex,single]
    ring
  have hu := (hi hx).mul_prod ey
  have hv := ex.mul_prod (hi hy)
  rw [hid]
  refine ⟨hu.sub hv,?_⟩
  rw [integral_sub hu hv,integral_prod_mul,integral_prod_mul,sub_nonneg]
  rw [mean,mean,tilt_eq,tilt_eq,average,average,
    div_le_div_iff₀ (integral_exp_pos ey) (integral_exp_pos ex)] at h
  rw [mul_comm (∫ a,E a ∂μ)]
  exact h

end Debye.Angular
