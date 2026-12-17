import DBRatioPeak
import DBTiltLimit
open Finset MeasureTheory
noncomputable section
namespace Debye.Grid.Anchor
open Onsager

variable {n k : ℕ} {d q a z bK C u : ℝ} {i : Site n}
    {ρ : Measure (Heights n)} [IsProbabilityMeasure ρ]

lemma phase_abs (A : ℝ) (θ x : Heights n) :
    |weightPhase A θ x| ≤ |A| * (∑ _ : Site n,(1:ℝ)) := by
  rw [weightPhase,abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => Real.abs_cos_le_one _)) (abs_nonneg _)

lemma front_cont (V : ℝ) (i : Site n) (θ : Heights n) :
    Continuous (front V i θ) := by
  unfold front phase
  fun_prop

lemma front_norm (V : ℝ) (i : Site n) (θ x : Heights n) : ‖front V i θ x‖ = |V| := by
  simp [front,phase_norm]

lemma series (A V : ℝ) (i : Site n) (θ : Heights n) :
    mean ρ A V i θ =
      ∑' k : ℕ, ((k.factorial:ℝ)⁻¹) • strike ρ A V i k θ := by
  have h₁ := (front_cont V i θ).measurable
  have h₂ := (weightPhase_cont (A:=A) θ).measurable
  have hi : Integrable (ExpTilt.cost (front V i θ) (weightPhase A θ)) ρ := by
    refine (integrable_const (Real.exp (2*(|A| * ∑ _ : Site n,(1:ℝ)))*|V|)).mono' ?_
      (ae_of_all _ fun x => ?_)
    · exact ((measurable_const.mul (by simpa only [Real.norm_eq_abs] using h₂.norm)).exp.mul h₁.norm).aestronglyMeasurable
    rw [ExpTilt.cost,Real.norm_eq_abs,front_norm,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (phase_abs A θ x) (by norm_num)))
      (abs_nonneg _)
  unfold mean
  rw [← ExpTilt.tsum_terms h₁ h₂ hi]
  refine tsum_congr fun k => ?_
  rw [ExpTilt.integral_term,strike]
  simp only [Complex.real_smul,Complex.ofReal_pow,factor,mul_comm]

def env (C u : ℝ) (k : ℕ) :=
  coeff (8*C) u (k+1) / ((k+1).factorial:ℝ)

def cap (d q z bK : ℝ) := ∑' k,env (scale d q z bK) (d/q) k

lemma env_summable (hc : 0 ≤ C) (hu : u < 1) :
    Summable (env C u) :=
  (summable_nat_add_iff 1).mpr
    (coeff_summable (mul_nonneg (by norm_num) hc) hu)

lemma cap_nn (d z bK : ℝ) (hq : q < 1) : 0 ≤ cap d q z bK := by
  have := scale_pos d z bK hq
  exact tsum_nonneg (fun k => by unfold env coeff;positivity)

lemma env_le (hc : 0 ≤ C) (u : ℝ) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * (2*(↑(k+1:ℕ):ℝ)*coeff C u (k+1)) ≤ env C u k := by
  have hn : (↑(k+1:ℕ):ℝ) ≤ 2^(k+1) := by
    exact_mod_cast Nat.lt_two_pow_self.le
  have h2 : (2:ℝ) ≤ 2^(k+1) := le_self_pow₀ (by norm_num) (by omega)
  have h : 2 * (↑(k+1:ℕ):ℝ) * (↑(k+1:ℕ):ℝ) ≤ 8^(k+1) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul h2 hn (by positivity) (by positivity))
      (by positivity : 0 ≤ (↑(k+1:ℕ):ℝ))).trans
      ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq
        (by rw [← mul_pow,← mul_pow];norm_num))
  rw [env,Nat.factorial_succ,Nat.cast_mul,le_div_iff₀ (by positivity)]
  calc
    _ = (2 * (↑(k+1:ℕ):ℝ) * (↑(k+1:ℕ):ℝ)) * coeff C u (k+1) := by field_simp
    _ ≤ 8^(k+1)*coeff C u (k+1) :=
      mul_le_mul_of_nonneg_right h (by unfold coeff;positivity)
    _ = _ := by simp only [coeff,mul_pow,mul_assoc]

variable (h : Peak i a d q)
include h

lemma Peak.asc (z bK : ℝ) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * (2*(↑(k+1:ℕ):ℝ) *
      costs (normalLaw n d) (act d z bK a) (amplitude d bK a) i k) ≤
      env (scale d q z bK) (d/q) k :=
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.cost z bK k) (by positivity))
    (by positivity)).trans (env_le (scale_pos d z bK h.upper).le _ _)

lemma Peak.lifted (z bK : ℝ) (θ : Heights n) (k : ℕ) :
    ‖(k.factorial:ℝ)⁻¹ •
      strike (normalLaw n d) (act d z bK a) (amplitude d bK a) i k θ‖ ≤
      env (scale d q z bK) (d/q) k := by
  have := Grid_normal h.pos n
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply le_trans _ (h.asc z bK k)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (strike_norm _ _ i k θ).trans
    (le_mul_of_one_le_left (by unfold costs;positivity) (by push_cast; linarith))

theorem Peak.bound (z bK : ℝ) (θ : Heights n) :
    ‖mean (normalLaw n d) (act d z bK a) (amplitude d bK a) i θ‖ ≤ cap d q z bK := by
  have := Grid_normal h.pos n
  have hs := env_summable (scale_pos d z bK h.upper).le
    ((div_lt_one (h.pos.trans h.margin)).mpr h.margin)
  have ht := Summable.of_norm_bounded hs (h.lifted z bK θ)
  rw [series]
  exact (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum (h.lifted z bK θ) hs)

theorem Peak.change (z bK : ℝ) {θ φ : Heights n} {δ : ℝ} (hh : ∀ i, |θ i - φ i| ≤ δ) :
    ‖mean (normalLaw n d) (act d z bK a) (amplitude d bK a) i θ -
      mean (normalLaw n d) (act d z bK a) (amplitude d bK a) i φ‖ ≤
      cap d q z bK * δ := by
  have := Grid_normal h.pos n
  have hs := env_summable (scale_pos d z bK h.upper).le
    ((div_lt_one (h.pos.trans h.margin)).mpr h.margin)
  have ht := Summable.of_norm_bounded hs (h.lifted z bK θ)
  have hu := Summable.of_norm_bounded hs (h.lifted z bK φ)
  rw [series,series,←ht.tsum_sub hu,cap,←tsum_mul_right]
  apply (norm_tsum_le_tsum_norm (ht.sub hu).norm).trans
  refine (ht.sub hu).norm.tsum_le_tsum (fun k => ?_) (hs.mul_right δ)
  change ‖_ • _ - _ • _‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (strike_change _ _ i k hh) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.asc z bK k)
    ((abs_nonneg _).trans (hh i)))
  exact le_of_eq (by ring)

end Debye.Grid.Anchor
