import DBPhaseSpike
import Mathlib.Tactic.FieldSimp
open Finset
noncomputable section
namespace Debye.Recovery

/-! # Summing the estimator envelope over a two-dimensional patch
A weighted small-ball bound is enough; points may coincide. -/
variable {I : Type*} {s : Finset I} {w x : I → ℝ} {α E W r : ℝ}

def SmallBall (s : Finset I) (w x : I → ℝ) (W : ℝ) : Prop :=
  ∀ t, 0 < t → ∑ i ∈ s with x i ≤ t, w i ≤ W * t^2

private theorem pack {t : Finset I} {q C : ℝ} {f : I → ℝ} {R A : ℕ → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hb : SmallBall s w x W)
    (ht : t ⊆ s) (hq : 0 ≤ q) (hq' : q < 1) (hc : 0 ≤ C)
    (hr : ∀ j, 0 < R j) (ha : ∀ j, 0 ≤ A j)
    (hk : ∀ j, W * (R j)^2 * A j ≤ C*q^j)
    (hp : ∀ i ∈ t, ∃ j, x i ≤ R j ∧ f i ≤ A j) :
    ∑ i ∈ t, w i * f i ≤ C * (1-q)⁻¹ := by
  classical
  let j : I → ℕ := fun i => if p : i ∈ t then (hp i p).choose else 0
  have hpair (i) (hi : i ∈ t) : x i ≤ R (j i) ∧ f i ≤ A (j i) := by
    simpa only [j, dite_eq_left hi] using (hp i hi).choose_spec
  have hsum (k : ℕ) :
      ∑ i ∈ t with j i = k, w i * f i ≤ C*q^k := by
    let B := t.filter fun i => j i = k
    refine le_trans (b := ∑ i ∈ B, w i * A k) ?_ ?_
    · refine sum_le_sum fun i hi => ?_
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
      exact mul_le_mul_of_nonneg_left (h₂ ▸ (hpair i h₁).2) (hw i (ht h₁))
    · rw [← sum_mul]
      have hB : B ⊆ s.filter fun i => x i ≤ R k := by
        intro i hi
        obtain ⟨h₁, h₂⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨ht h₁, h₂ ▸ (hpair i h₁).1⟩
      refine le_trans ?_ (hk k)
      refine mul_le_mul_of_nonneg_right ?_ (ha k)
      exact (sum_le_sum_of_subset_of_nonneg hB
        (fun i hi _ => hw i (mem_filter.mp hi).1)).trans (hb _ (hr k))
  have hm : ∀ i ∈ t, j i ∈ t.image j := fun i hi => mem_image_of_mem j hi
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum (fun i _ => hsum i)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [← tsum_geometric_of_lt_one hq hq']
  exact (hasSum_geometric_of_lt_one hq hq').summable.sum_le_tsum _
    (fun i _ => pow_nonneg hq i)

def envelopeConst (α E : ℝ) :=
  16 * cap α E * (1 - (2:ℝ)^α / 4)⁻¹ + 128

lemma below_two (ha : α < 2) : (2:ℝ)^α / 4 < 1 := by
  have ht := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) ha
  norm_num at ht
  linarith

lemma envelopeConst_pos (ha : α < 2) (E : ℝ) : 0 < envelopeConst α E := by
  have hn := sub_pos.mpr (below_two ha)
  unfold envelopeConst cap
  positivity

private lemma pack_inside (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 < x i)
    (hW : 0 ≤ W) (hb : SmallBall s w x W)
    (hr : 0 < r) (ha : 0 ≤ α) (ht : α < 2) :
    ∑ i ∈ s with x i ≤ 4*r, w i * spike α E r (x i) ≤
    16 * cap α E * W * r^2 * (1 - (2:ℝ)^α / 4)⁻¹ := by
  have hp : 0 < cap α E := by unfold cap; positivity
  refine pack (R := fun j => 4*r/2^j)
    (A := fun j => cap α E * ((2:ℝ)^α)^j)
    hw hb (filter_subset _ _) (by positivity) (below_two ht)
    (by positivity) (fun _ => by positivity) (fun _ => by positivity) ?_ ?_
  · intro j
    rw [div_pow, div_pow, show (4:ℝ)^j=(2^j)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    apply le_of_eq; ring
  · intro i hi
    obtain ⟨hi', hi₁⟩ := mem_filter.mp hi
    have hi₀ := hx i hi'
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
      ((one_le_div hi₀).mpr hi₁) (show (1:ℝ)<2 by norm_num)
    refine ⟨j, ?_, ?_⟩
    · exact (le_div_iff₀ (by positivity)).mpr <| by
        rw [mul_comm]; exact (le_div_iff₀ hi₀).mp hj
    · rw [spike, ite_eq_left hi₁, cap, peak, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm α (↑j : ℝ),
        Real.rpow_natCast_mul (by norm_num), ← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ ha
      rw [pow_succ] at hj'
      have a₀ := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=j)
      linarith [show 4*r/x i = 2*(2*r/x i) by ring]

private lemma pack_outside (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 < x i)
    (hW : 0 ≤ W) (hb : SmallBall s w x W) (hr : 0 < r) (α E : ℝ) :
    ∑ i ∈ s with ¬x i ≤ 4*r, w i * spike α E r (x i) ≤
    64 * W * r^2 * (1 - (1:ℝ)/2)⁻¹ := by
  refine pack (R := fun j => 8*r*2^j)
    (A := fun j => (1/8)^j)
    hw hb (filter_subset _ _) (by norm_num) (by norm_num)
    (by positivity) (fun _ => by positivity) (fun _ => by positivity) ?_ ?_
  · intro j
    rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, mul_assoc, mul_assoc, mul_assoc, ← mul_pow]
    norm_num
    apply le_of_eq; ring
  · intro i hi
    obtain ⟨hi', hi₁⟩ := mem_filter.mp hi
    have hi₀ := hx i hi'
    have hr₁ : 0 < 4*r := by positivity
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
      ((one_le_div hr₁).mpr (le_of_not_ge hi₁)) (show (1:ℝ)<2 by norm_num)
    rw [pow_succ, div_lt_iff₀ hr₁] at hj'
    rw [le_div_iff₀ hr₁] at hj
    refine ⟨j, by linarith, ?_⟩
    rw [spike, ite_eq_right hi₁]
    have hq : r/x i ≤ 1/(2^j) := by
      rw [div_le_div_iff₀ hi₀ (by positivity)]; nlinarith
    refine (pow_le_pow_left₀ (by positivity) hq 3).trans ?_
    rw [div_pow, ← pow_mul, mul_comm j, pow_mul, div_pow]
    norm_num

theorem spike_total (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 < x i)
    (hW : 0 ≤ W) (hb : SmallBall s w x W)
    (hr : 0 < r) (ha : 0 ≤ α) (ht : α < 2) :
    ∑ i ∈ s, w i * spike α E r (x i) ≤ envelopeConst α E * W * r^2 := by
  rw [← sum_filter_add_sum_filter_not s (fun i => x i ≤ 4*r)]
  refine (add_le_add (pack_inside hw hx hW hb hr ha ht)
    (pack_outside hw hx hW hb hr α E)).trans ?_
  unfold envelopeConst
  apply le_of_eq; ring

end Debye.Recovery
