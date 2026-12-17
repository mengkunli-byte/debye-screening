import DBExpMark
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! From subfactorial Onsager bounds on the even diagonal to a uniform
exponential moment for every fixed exponential parameter. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Onsager

def coeff (C a : ℝ) (n : ℕ) : ℝ := C^n * ((n:ℝ)^n)^a

variable {C a : ℝ}
theorem coeff_summable (hc : 0 ≤ C) (ha : a < 1) :
    Summable (fun n : ℕ => coeff C a n / (n.factorial:ℝ)) := by
  apply (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).of_norm_bounded_eventually_nat
  have H := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [H.eventually (eventually_ge_atTop (2 * C * Real.exp 1)),
    eventually_gt_atTop (0 : ℕ)] with n h hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnn : 0 ≤ (n:ℝ) := hn0.le
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold coeff; positivity)]
  have ht : C * (n:ℝ)^a ≤ (1/2 / Real.exp 1) * n := by
    change 2 * C * Real.exp 1 ≤ (n:ℝ)^(1-a) at h
    rw [Real.rpow_sub hn0, Real.rpow_one] at h
    have hl := (le_div_iff₀ (Real.rpow_pos_of_pos hn0 _)).mp h
    rw [div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos 1)]
    linarith
  rw [coeff, ← Real.rpow_natCast_mul hnn, mul_comm (n:ℝ) a, Real.rpow_mul_natCast hnn,
    ← mul_pow]
  apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht n)
    (by positivity))
  rw [mul_pow,mul_div_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ hnn n)
    (by positivity))
  rw [show Real.exp n = (Real.exp 1)^n by rw [← Real.exp_nat_mul, mul_one],
    ← mul_pow,div_mul_cancel₀ _ (Real.exp_pos _).ne']

theorem even_summable (hc : 0 ≤ C) (ha : a < 1) :
    Summable (fun n : ℕ => coeff C a (2*n) / ((2*n).factorial:ℝ)) :=
  (coeff_summable hc ha).comp_injective (i := fun n : ℕ => 2*n)
    (by intro a b h; dsimp at h; omega)

def expBound (C a t : ℝ) : ℝ :=
  2 * ∑' n : ℕ, coeff (t*C) a (2*n) / ((2*n).factorial:ℝ)

def Moments (μ : Law) (w : Weight) (C a : ℝ) : Prop :=
  ∀ n : ℕ, Integrable (fun x : Sample => ‖x.2 w‖^(2*n)) μ ∧
    (∫ x, ‖x.2 w‖^(2*n) ∂μ) ≤ coeff C a (2*n)

variable {μ : Law} [IsProbabilityMeasure μ] {w : Weight} {t : ℝ}

theorem Moments.exp (hm : Moments μ w C a) (hc : 0 ≤ C) (ha : a < 1) (ht : 0 < t) :
    Integrable (fun x : Sample => Real.exp (t * ‖x.2 w‖)) μ ∧
    (∫ x, Real.exp (t * ‖x.2 w‖) ∂μ) ≤ expBound C a t := by
  let F (n : ℕ) (x : Sample) := (t*‖x.2 w‖)^(2*n) / ((2*n).factorial:ℝ)
  have hf (n : ℕ) : Integrable (F n) μ := by
    simp only [F,mul_pow]
    exact ((hm n).1.const_mul _).div_const _
  have hn (n : ℕ) (x : Sample) : 0 ≤ F n x := by unfold F; positivity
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
  have hcosh (x : Sample) : ∑' n, F n x = Real.cosh (t*‖x.2 w‖) :=
    (Real.hasSum_cosh _).tsum_eq
  simp_rw [hcosh] at he
  have hlo := hsum.le_tsum 0 (fun n _ => hnn n)
  rw [he] at hlo
  have hc0 : (∫ x, F 0 x ∂μ) = 1 := by simp [F]
  rw [hc0] at hlo
  have hi := Integrable.of_integral_ne_zero ((zero_lt_one.trans_le hlo).ne')
  have hb (x : Sample) :
      Real.exp (t*‖x.2 w‖) ≤ 2 * Real.cosh (t*‖x.2 w‖) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(t*‖x.2 w‖))]
  have hmexp : Measurable (fun x : Sample => Real.exp (t*‖x.2 w‖)) :=
    (measurable_const.mul (absoluteMark_meas w)).exp
  have heint := (hi.const_mul (2:ℝ)).mono' hmexp.aestronglyMeasurable
    (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hb x))
  refine ⟨heint,(integral_mono heint (hi.const_mul (2:ℝ)) hb).trans ?_⟩
  rw [integral_const_mul,← he,expBound]
  exact mul_le_mul_of_nonneg_left (hsum.tsum_le_tsum hu hs) (by norm_num)

theorem exponential {I : Type*} {ν : I → Law} {l : Filter I}
    [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ w : Weight, ∃ C a : ℝ, 0 ≤ C ∧ a < 1 ∧ ∀ᶠ i in l, Moments (ν i) w C a) :
    UniformVertexExp ν l := by
  intro w t ht
  obtain ⟨C,a,hc,ha,hM⟩ := h w
  exact ⟨expBound C a t,hM.mono fun _ hm => hm.exp hc ha ht⟩

end Debye.Onsager
