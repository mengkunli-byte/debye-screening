import DBCellEnvelope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
Finite-scale flatness from a bounded potential for nonnegative slopes.
All slopes and all finite depth windows are explicit. No compactness,
measurable curve selection, or area formula is assumed.
-/
noncomputable section
open Finset
namespace Debye.Cross

def slope (f : ℕ → ℝ) (a r : ℕ) := (f (a+r) - f a) / r

def pot (s : ℝ) := 1 / (1+s)

def remCost (s t : ℝ) := pot s - pot t + (s-t) / (1+t)^2

def coeff (M c : ℝ) := (1+c)*(1+M)^2

lemma remCost_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    remCost s t = (s-t)^2 / ((1+s)*(1+t)^2) := by
  unfold remCost pot
  field_simp
  ring

lemma remCost_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ remCost s t := by
  rw [remCost_eq hs ht]
  positivity

lemma slope_nonneg {f : ℕ → ℝ} (hf : Monotone f) (a r : ℕ) :
    0 ≤ slope f a r :=
  div_nonneg (sub_nonneg.mpr (hf (by omega))) (by positivity)

lemma slope_mul (f : ℕ → ℝ) (a : ℕ) {r : ℕ} (hr : 0 < r) :
    slope f a r * r = f (a+r)-f a :=
  div_mul_cancel₀ _ (by positivity : (r:ℝ) ≠ 0)

lemma slope_double (f : ℕ → ℝ) (a : ℕ) {r : ℕ} (hr : 0 < r) :
    slope f a (2*r) = (slope f a r + slope f (a+r) r)/2 := by
  unfold slope
  rw [show a+2*r = a+r+r by omega]
  push_cast
  field_simp
  ring

lemma bound_dev {s t M c ε : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ht' : t ≤ M) (hc : 0 ≤ c) (he : 0 ≤ ε) (hc' : 1+M ≤ ε*c) :
    |s-t| ≤ ε + coeff M c * remCost s t := by
  have hm := ht.trans ht'
  have hp : 0 ≤ coeff M c := by unfold coeff; positivity
  rcases le_or_gt |s-t| ε with h|h
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg hp (remCost_nonneg hs ht)))
  have hh : 1+s ≤ |s-t| *(1+c) := by
    nlinarith [le_abs_self (s-t), mul_le_mul_of_nonneg_right h.le hc]
  have hhh : (1+s)*(1+t)^2 ≤ |s-t| * coeff M c := by
    unfold coeff
    rw [← mul_assoc]
    gcongr
  have hhh' := mul_le_mul_of_nonneg_left hhh (abs_nonneg (s-t))
  apply le_add_of_nonneg_of_le he
  rw [remCost_eq hs ht, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ |s-t| * (|s-t| * coeff M c) := hhh'
    _ = _ := by rw [← mul_assoc, ← sq, sq_abs, mul_comm]

def level (f : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, a, r => pot (slope f a r)
  | k+1, a, r => (level f k a (r/2)+level f k (a+r/2) (r/2))/2

lemma level_double (f : ℕ → ℝ) (k a r : ℕ) :
    level f (k+1) a (2*r) = (level f k a r + level f k (a+r) r)/2 := by
  simp only [level, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

lemma level_bounds {f : ℕ → ℝ} (hf : Monotone f) (k a r : ℕ) :
    0 ≤ level f k a r ∧ level f k a r ≤ 1 := by
  induction k generalizing a r with
  | zero =>
    have := slope_nonneg hf a r
    simp only [level, pot]
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  | succ k ih =>
    have h₁ := ih a (r/2)
    have h₂ := ih (a+r/2) (r/2)
    rw [level]
    constructor <;> linarith

def excess (f : ℕ → ℝ) (k a r : ℕ) (t : ℝ) :=
  level f k a r - pot t + (slope f a r-t)/(1+t)^2

lemma excess_double (f : ℕ → ℝ) (k a : ℕ) {r : ℕ} (hr : 0 < r) (t : ℝ) :
    excess f (k+1) a (2*r) t =
      (excess f k a r t + excess f k (a+r) r t)/2 := by
  unfold excess
  rw [level_double, slope_double _ _ hr]
  ring

lemma level_mono {f : ℕ → ℝ} (hf : Monotone f) (k a r : ℕ)
    (hr : 0 < r) (hd : 2^k ∣ r) :
    pot (slope f a r) ≤ level f k a r := by
  induction k generalizing a r with
  | zero => exact le_rfl
  | succ k ih =>
    obtain ⟨u,hu⟩ := hd
    rw [pow_succ', mul_assoc] at hu
    let b := 2^k*u
    change r = 2*b at hu
    subst r
    have hb : 0 < b := by omega
    have hbu : 2^k ∣ b := dvd_mul_right _ _
    let t := slope f a (2*b)
    have h₁ := remCost_nonneg (slope_nonneg hf a b) (slope_nonneg hf a (2*b))
    have h₂ := remCost_nonneg (slope_nonneg hf (a+b) b) (slope_nonneg hf a (2*b))
    change 0 ≤ remCost _ t at h₁ h₂
    have he : remCost (slope f a b) t + remCost (slope f (a+b) b) t =
        pot (slope f a b) + pot (slope f (a+b) b) - 2*pot t := by
      unfold remCost t
      rw [slope_double f a hb]
      ring
    rw [level_double]
    change pot t ≤ _
    linarith [ih a b hb hbu, ih (a+b) b hb hbu]

lemma dev_excess {f : ℕ → ℝ} (hf : Monotone f) (k a r : ℕ)
    (hr : 0 < r) (hd : 2^k ∣ r)
    {t M c ε : ℝ} (ht : 0 ≤ t) (ht' : t ≤ M)
    (hc : 0 ≤ c) (he : 0 ≤ ε) (hc' : 1+M ≤ ε*c) :
    |slope f a r - t| ≤ ε + coeff M c * excess f k a r t := by
  have hp : 0 ≤ coeff M c := by unfold coeff; positivity
  apply (bound_dev (slope_nonneg hf a r) ht ht' hc he hc').trans
  unfold remCost excess
  gcongr
  exact level_mono hf k a r hr hd

def err (f : ℕ → ℝ) (a x : ℕ) (t : ℝ) :=
  f x - f a - ((x:ℝ)-a)*t

lemma err_endpoint {f : ℕ → ℝ} (hf : Monotone f) (k a r : ℕ)
    (hr : 0 < r) (hd : 2^k ∣ r)
    {t M c ε : ℝ} (ht : 0 ≤ t) (ht' : t ≤ M)
    (hc : 0 ≤ c) (he : 0 ≤ ε) (hc' : 1+M ≤ ε*c) :
    |err f a (a+r) t| ≤ r*(ε + coeff M c * excess f k a r t) := by
  have heq : err f a (a+r) t = (r:ℝ)*(slope f a r-t) := by
    unfold err
    push_cast
    linear_combination -slope_mul f a hr
  rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
  exact mul_le_mul_of_nonneg_left (dev_excess hf k a r hr hd ht ht' hc he hc') (by positivity)

lemma err_all {f : ℕ → ℝ} (hf : Monotone f) (k a r x : ℕ)
    (hr : 0 < r) (hd : 2^k ∣ r)
    {t M c ε : ℝ} (ht : 0 ≤ t) (ht' : t ≤ M)
    (hc : 0 ≤ c) (he : 0 ≤ ε) (hc' : 1+M ≤ ε*c)
    (hx : a ≤ x) (hx' : x ≤ a+r) :
    |err f a x t| ≤ r*(ε + coeff M c * excess f k a r t) + r*t/2^k := by
  induction k generalizing a r with
  | zero =>
    have he₁ := err_endpoint hf 0 a r hr hd ht ht' hc he hc'
    have hnn := (abs_nonneg _).trans he₁
    have h₁ : 0 ≤ ((x:ℝ)-a)*t := mul_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast hx)) ht
    have h₂ : ((x:ℝ)-a)*t ≤ (r:ℝ)*t := by
      apply mul_le_mul_of_nonneg_right _ ht
      exact sub_le_iff_le_add'.mpr (by exact_mod_cast hx')
    rw [pow_zero, div_one, abs_le]
    unfold err at *
    push_cast at he₁
    constructor <;> linarith [hf hx, hf hx', le_abs_self (f (a+r)-f a-((a:ℝ)+r-a)*t)]
  | succ k ih =>
    obtain ⟨u,hu⟩ := hd
    rw [pow_succ', mul_assoc] at hu
    let b := 2^k*u
    change r = 2*b at hu
    subst r
    have hb : 0 < b := by omega
    have hd' : 2^k ∣ b := dvd_mul_right _ _
    have h₁ := err_endpoint hf k a b hb hd' ht ht' hc he hc'
    have h₂ := err_endpoint hf k (a+b) b hb hd' ht ht' hc he hc'
    have haux : ((2*b:ℕ):ℝ)*t/2^(k+1) = (b:ℝ)*t/2^k := by
      push_cast
      rw [pow_succ]
      ring
    rw [excess_double f k a hb, haux]
    push_cast
    rcases le_total x (a+b) with hx₁|hx₁
    · linarith [ih a b hb hd' hx hx₁, abs_nonneg (err f (a+b) (a+b+b) t)]
    · have hsplit : err f a x t = err f a (a+b) t + err f (a+b) x t := by unfold err; ring
      rw [hsplit]
      apply (abs_add_le _ _).trans
      linarith [ih (a+b) b hb hd' hx₁ (by omega)]

def credit (f : ℕ → ℝ) (k a r : ℕ) := level f k a r - pot (slope f a r)
def window (f : ℕ → ℝ) (k a r : ℕ) :=
  ∑ j ∈ range k, (1 - level f j a r)

lemma window_bounds {f : ℕ → ℝ} (hf : Monotone f) (k a r : ℕ) :
    0 ≤ window f k a r ∧ window f k a r ≤ k := by
  constructor
  · exact sum_nonneg (fun j _ => sub_nonneg.mpr (level_bounds hf j a r).2)
  · have h : window f k a r ≤ ∑ _j ∈ range k, (1:ℝ) :=
      sum_le_sum (fun j _ => by linarith [(level_bounds hf j a r).1])
    simpa using h

lemma window_gain (f : ℕ → ℝ) (k a b : ℕ) :
    window f k a (2*b) = (window f k a b + window f k (a+b) b)/2 + credit f k a (2*b) := by
  unfold window credit
  have h := sum_range_sub (fun j => 1-level f j a (2*b)) k
  have h₁ : (∑ j ∈ range k, (1 - level f (j+1) a (2*b))) =
      ((∑ j ∈ range k, (1 - level f j a b)) +
       ∑ j ∈ range k, (1 - level f j (a+b) b))/2 := by
    rw [← sum_add_distrib, Finset.sum_div]
    exact sum_congr rfl (fun j _ => by rw [level_double]; ring)
  rw [sum_sub_distrib, h₁, show level f 0 a (2*b) = pot (slope f a (2*b)) from rfl] at h
  linarith

end Debye.Cross
