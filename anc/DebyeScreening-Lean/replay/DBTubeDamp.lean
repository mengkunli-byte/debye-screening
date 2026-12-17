import DBTubeFinal
import DBMeanWarm

/-! Patch comparison on the complete box and the live square of an
isolated strip. All constants are common to all strip aspect ratios,
and the minimum sufficiently large radius may depend on the level. -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Debye.Cross.Cordon
open Grid
variable {r J N n k : ℕ} {D : Strip} {η d z bK C K : ℝ}

/-- The comparison only uses squares large enough to erase the common angle. -/
def Paid (t K : ℝ) (N k : ℕ) : Prop :=
  (N:ℝ)*K ≤ k ∧ 1 ≤ t*(k:ℝ)^2 ∧ Real.exp (-t*(k:ℝ)^2/K)*(k:ℝ)^2 ≤ (N:ℝ)^2

lemma pay_limit (hk : 0 < K) (H : ℕ) (hH : 0 < H) :
    ∀ᶠ r : ℕ in atTop, ∀ N : ℕ, 0 < N → ∀ k : ℕ,
    r*N ≤ H*k → k ≤ Cross.side (4*r*N) → Paid (heat (4*r) * (mesh N)^2) K N k := by
  let M : ℝ := 192*H
  have hm : 0 < M := by unfold M;positivity
  have hL : Tendsto (fun r : ℕ => Real.log (192*(r:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  filter_upwards [hL.eventually (eventually_ge_atTop ((1+4*K)*M^2)),
    hL.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop ((H:ℝ)*K)),
    eventually_gt_atTop 0] with r hm₁ hm₂ hr hr'
  intro N hn k hl hu
  let L := Real.log (192*(r:ℝ))
  have hL' : 1 ≤ L := hm₂
  have hL0 : 0 < L := by linarith
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr'
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hh : (r:ℝ)*N ≤ (H:ℝ)*k := by exact_mod_cast hl
  have hh' : (N:ℝ)*K ≤ k := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<H by positivity)
    linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) N)]
  let t := heat (4*r) * (mesh N)^2
  have he : t = L^6 / (192*(r:ℝ)*N)^2 := by
    unfold t heat mesh L
    push_cast
    rw [show (48:ℝ)*(4*r) = 192*(r:ℝ) by ring, mul_pow]
    field_simp
  have hpay : (1+4*K)*L ≤ t*k^2 := by
    rw [he,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (1+4*K)*L * (M*k)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity) (by unfold M; linarith) 2) (by positivity)
      _ = ((1+4*K)*M^2) * L * (k:ℝ)^2 := by ring
      _ ≤ L*L * (k:ℝ)^2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hm₁ hL0.le) (sq_nonneg _)
      _ ≤ L^6 * (k:ℝ)^2 := by
        rw [←sq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL' (by decide)) (sq_nonneg _)
  refine ⟨hh',by change 1 ≤ t*(k:ℝ)^2; nlinarith,?_⟩
  have hside : (k:ℝ) ≤ 192*(r:ℝ)*N+1 := by
    have hu' : k ≤ 192*r*N+1 := by unfold Cross.side at hu; ring_nf at hu ⊢; omega
    exact_mod_cast hu'
  have hf : (k:ℝ) ≤ (192*(r:ℝ))^2 * N := by
    have hr₂ : 192*(r:ℝ)+1 ≤ (192*(r:ℝ))^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hr₂ (Nat.cast_nonneg (α:=ℝ) N)]
  have hex : Real.exp (-t*k^2/K) ≤ ((192*(r:ℝ))^4)⁻¹ := by
    have hel : Real.exp (4*L) = (192*(r:ℝ))^4 := by
      rw [show 4*L = (↑(4:ℕ):ℝ)*L by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)]
    rw [←hel,←Real.exp_neg,Real.exp_le_exp,div_le_iff₀ hk]
    linarith
  calc
    _ ≤ ((192*(r:ℝ))^4)⁻¹*((192*(r:ℝ))^2*N)^2 :=
      mul_le_mul hex (pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by field_simp

end Debye.Cross.Cordon
