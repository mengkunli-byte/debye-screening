import DBSubHeat

open Finset
noncomputable section
namespace Debye.Walk

def rho (a b x y : ℤ) : ℝ := ((x:ℝ)-a)^2 + ((y:ℝ)-b)^2

lemma rho_pos (a b x y : ℤ) : 0 ≤ rho a b x y := by unfold rho; positivity

def SubLevel (f : ℤ → ℤ → ℝ) (x y : ℤ) : Prop :=
  4 * f x y ≤ f (x+1) y + f x (y+1) + f x (y-1) + f (x-1) y

lemma lower {g f : ℤ → ℤ → ℝ} {D : ℝ} {a b : ℤ}
    (hD : 0 ≤ D) (hg : ∀ x y, 0 ≤ g x y) (hf : ∀ x y,f x y ≤ g x y)
    (hF : 0 ≤ f a b) (hm : ∀ x y,f x y ≤ 4*f a b)
    (hs : ∀ x y,16 * rho a b x y < D → SubLevel f x y)
    (n : ℕ) (x y : ℤ) :
    D * f x y ≤ D * heat g n x y + (64*f a b)*(rho a b x y+n) := by
  induction n generalizing x y with
  | zero =>
    rw [start,Nat.cast_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left (hf _ _) hD).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (rho_pos _ _ _ _)))
  | succ n ih =>
    by_cases hp : 16*rho a b x y < D
    · have h₁ := mul_le_mul_of_nonneg_left (hs x y hp) hD
      have h₂ := congrArg (fun t => D*t) (step g n x y)
      have h₃ : rho a b (x+1) y + rho a b x (y+1) + rho a b x (y-1) + rho a b (x-1) y =
          4 + 4*rho a b x y := by unfold rho; push_cast; ring
      rw [Nat.cast_succ]
      linarith only [congrArg (fun t => (64*f a b)*t) h₃,h₁,h₂,ih (x+1) y, ih x (y+1),ih x (y-1),ih (x-1) y]
    · have h₁ : D ≤ 16*rho a b x y + 16*((n.succ:ℕ):ℝ) :=
        (not_lt.mp hp).trans (le_add_of_nonneg_right (by positivity))
      have h₂ := mul_le_mul_of_nonneg_left (hm x y) hD
      linarith only [mul_le_mul_of_nonneg_right h₁ hF,h₂,
        mul_nonneg hD (nonneg hg n.succ x y)]

lemma middle {g f : ℤ → ℤ → ℝ} {D : ℝ} {a b : ℤ}
    (hD : 0 ≤ D) (hg : ∀ x y, 0 ≤ g x y) (hf : ∀ x y,f x y ≤ g x y)
    (hF : 0 ≤ f a b) (hm : ∀ x y,f x y ≤ 4*f a b)
    (hs : ∀ x y,16 * rho a b x y < D → SubLevel f x y)
    {S : Finset ℤ} (ho : ∀ x y,x ∉ S ∨ y ∉ S → g x y = 0) :
    D * f a b ≤ 512 * (∑ i ∈ S,∑ j ∈ S,g i j) := by
  let n := ⌊D/256⌋₊
  have hn : (n:ℝ) ≤ D/256 := Nat.floor_le (by positivity)
  have hn' : D/256 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have ht := lower hD hg hf hF hm hs (2*n) a b
  rw [show rho a b a b = 0 by simp [rho],zero_add,Nat.cast_mul,Nat.cast_ofNat] at ht
  have h₁ : D * f a b ≤ 2 * D * heat g (2*n) a b := by
    linarith only [ht,mul_le_mul_of_nonneg_right hn hF]
  linarith only [h₁,mul_le_mul_of_nonneg_right hn'.le (nonneg hg (2*n) a b),
    upper hg ho n a b]

end Debye.Walk
