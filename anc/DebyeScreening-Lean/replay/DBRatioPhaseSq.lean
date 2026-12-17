import DBRatioChange

/-! Exponential integrability of the tilted density, uniform over all
boundary phases, from the actual Dirichlet Gibbs characteristic estimate. -/
open MeasureTheory Finset Filter
noncomputable section
namespace Debye
namespace Onsager

lemma exp_of_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℂ} {C a t : ℝ} (hf0 : Measurable f)
    (hm : ∀ k : ℕ, Integrable (fun x => ‖f x‖^(2*k)) μ ∧
      (∫ x, ‖f x‖^(2*k) ∂μ) ≤ coeff C a (2*k))
    (hc : 0 ≤ C) (ha : a < 1) (ht : 0 < t) :
    Integrable (fun x => Real.exp (t * ‖f x‖)) μ ∧
      (∫ x, Real.exp (t * ‖f x‖) ∂μ) ≤ expBound C a t := by
  let F (n : ℕ) (x : Ω) := (t*‖f x‖)^(2*n) / ((2*n).factorial:ℝ)
  have hf (n : ℕ) : Integrable (F n) μ := by
    simp only [F,mul_pow]
    exact ((hm n).1.const_mul _).div_const _
  have hn (n : ℕ) (x : Ω) : 0 ≤ F n x := by unfold F; positivity
  have hu (n : ℕ) : (∫ x, F n x ∂μ) ≤ coeff (t*C) a (2*n) / ((2*n).factorial:ℝ) := by
    simp only [F,mul_pow,integral_div,integral_const_mul]
    rw [coeff,mul_pow,mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hm n).2 (by positivity))
      (by positivity)
  have hs := even_summable (mul_nonneg ht.le hc) ha
  have hnn (n : ℕ) : 0 ≤ ∫ x, F n x ∂μ := integral_nonneg (hn n)
  have hsum := Summable.of_nonneg_of_le hnn hu hs
  have hnrm : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _ _)] using hsum
  have he := integral_tsum_of_summable_integral_norm hf hnrm
  have hcosh (x : Ω) : ∑' n, F n x = Real.cosh (t*‖f x‖) :=
    (Real.hasSum_cosh _).tsum_eq
  simp_rw [hcosh] at he
  have hlo := hsum.le_tsum 0 (fun n _ => hnn n)
  rw [he] at hlo
  have hc0 : (∫ x, F 0 x ∂μ) = 1 := by simp [F]
  rw [hc0] at hlo
  have hi := Integrable.of_integral_ne_zero ((zero_lt_one.trans_le hlo).ne')
  have hb (x : Ω) :
      Real.exp (t*‖f x‖) ≤ 2 * Real.cosh (t*‖f x‖) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(t*‖f x‖))]
  have hmexp : Measurable (fun x : Ω => Real.exp (t*‖f x‖)) :=
    (measurable_const.mul hf0.norm).exp
  have heint := (hi.const_mul (2:ℝ)).mono' hmexp.aestronglyMeasurable
    (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hb x))
  refine ⟨heint,(integral_mono heint (hi.const_mul (2:ℝ)) hb).trans ?_⟩
  rw [integral_const_mul,← he,expBound]
  exact mul_le_mul_of_nonneg_left (hsum.tsum_le_tsum hu hs) (by norm_num)

end Onsager
namespace Grid
open Onsager

variable {d q bK z S L a : ℝ} {n : ℕ}

def waveBudget (d q bK S L : ℝ) :=
  L*S^2 * baseH d bK * (rowCost q+1)^(d/q)

theorem waveBudget_nn (d bK S : ℝ) (he : q < 1) (hL : 0 ≤ L) :
    0 ≤ waveBudget d q bK S L := by
  have := rowCost_pos he
  have := baseH_pos d bK
  unfold waveBudget
  positivity

structure LocalBox (n : ℕ) (a S d q : ℝ) : Prop where
  pos : 0 < d
  margin : d < q
  upper : q < 1
  sites : 0 < n
  step : 0 < a
  inner : 1 ≤ n*a
  outer : n*a ≤ S

namespace LocalBox
variable (h : LocalBox n a S d q)
include h

lemma wave_bound_even (hL : 0 ≤ L) {b : Site n → ℂ}
    (hb : ∀ i,‖b i‖ ≤ amplitude d bK a * (L*a^2)) (k : ℕ) :
    (∫ x, ‖wave b x‖^(2*k) ∂normalLaw n d) ≤ coeff (waveBudget d q bK S L) (d/q) (2*k) := by
  have hp := h.pos.trans h.margin
  have ha := h.step
  have := Grid_normal h.pos n
  refine wave_plain ha (mesh_rows hp.le h.upper h.sites)
    (mul_nonneg hL (sq_nonneg S)) (baseH_pos d bK).le (div_nonneg h.pos.le hp.le)
    ((div_lt_one hp).mpr h.margin).le
    (Shell.bare_D 0 bK h.pos hp ha zero_lt_one h.inner) b ?_ k
  intro i
  apply (hb i).trans
  rw [mul_assoc L (S^2)]
  have := mass_nonneg i
  have : 0 ≤ amplitude d bK a := by unfold amplitude;positivity
  gcongr
  exact area_site ha.le h.outer i

end LocalBox

def densityCost (d q bK z S : ℝ) :=
  1 + |expBound (waveBudget d q bK S |z|) (d/q) 4|

lemma densityCost_one (d q bK z S : ℝ) : 1 ≤ densityCost d q bK z S :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem LocalBox.phase_sq (h : LocalBox n a S d q) (θ : Heights n) :
    SqBound (normalLaw n d)
      (fun x => Real.exp (weightPhase (act d z bK a) θ x)^2)
      ((densityCost d q bK z S)^2) := by
  have := Grid_normal h.pos n
  let b := phaseWave (act d z bK a) θ
  have ha := h.step
  have hp : 0 ≤ amplitude d bK a := by unfold amplitude; positivity
  have hb (i : Site n) : ‖b i‖ ≤ amplitude d bK a * (|z| *a^2) := by
    simp only [b,phaseWave,norm_mul,Complex.norm_real,phase_norm,mul_one,act,
      Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg (sq_nonneg a)]
    exact le_of_eq (by ring)
  have hv := exp_of_bound (μ:=normalLaw n d) (wave_cont b).measurable
    (fun k => ⟨wave_int b _,h.wave_bound_even (abs_nonneg _) hb k⟩)
    (waveBudget_nn d bK S h.upper (abs_nonneg z))
    ((div_lt_one (h.pos.trans h.margin)).mpr h.margin) (by norm_num : (0:ℝ)<4)
  let f (x : Heights n) := Real.exp (weightPhase (act d z bK a) θ x)^2
  have hme : Measurable f := (weightPhase_cont θ).rexp.measurable.pow_const _
  have hpt (x : Heights n) : f x ^ 2 ≤ Real.exp (4*‖wave b x‖) := by
    rw [show f x ^ 2 = Real.exp (4*weightPhase (act d z bK a) θ x) by
      unfold f;rw [sq,sq,←Real.exp_add,←Real.exp_add];congr 1;ring]
    apply Real.exp_le_exp.mpr
    rw [←phase_read]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)
  have hi : Integrable (fun x => f x ^ 2) (normalLaw n d) := hv.1.mono'
    (hme.pow_const _).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hpt x)
  refine ⟨sq_nonneg _,(memLp_two_iff_integrable_sq hme.aestronglyMeasurable).2 hi,
    (integral_mono hi hv.1 hpt).trans (hv.2.trans ?_)⟩
  have hm := densityCost_one d q bK z S
  refine le_trans (le_trans (le_abs_self _) (le_add_of_nonneg_left zero_le_one)) ?_
  exact (le_self_pow₀ hm (by decide : 2 ≠ 0)).trans (le_self_pow₀
    (one_le_pow₀ hm) (by decide : 2 ≠ 0))

end Grid
end Debye
