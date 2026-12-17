import DBSubLower

open Finset
noncomputable section
namespace Debye.Walk

def depth (R x y : ℤ) := R - max |x| |y|

lemma interior {a b x y d : ℤ} (hd : 0 ≤ d) (h : 16 * rho a b x y < (d:ℝ)^2) :
    4*|x-a| < d ∧ 4*|y-b| < d := by
  unfold rho at h
  have hp : 0 ≤ (d:ℝ) := by exact_mod_cast hd
  constructor
  · have hq : (4*((x:ℝ)-a))^2 < (d:ℝ)^2 := by
      linarith only [h,sq_nonneg ((y:ℝ)-b)]
    rw [sq_lt_sq,abs_of_nonneg hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at hq
    exact_mod_cast hq
  · have hq : (4*((y:ℝ)-b))^2 < (d:ℝ)^2 := by
      linarith only [h,sq_nonneg ((x:ℝ)-a)]
    rw [sq_lt_sq,abs_of_nonneg hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at hq
    exact_mod_cast hq

lemma hit {R a b i j d : ℤ} {f : ℤ → ℤ → ℝ}
    (hd : 0 < d) (hh : d ≤ 2*depth R i j)
    (h0 : ∀ x ∈ Icc (-R) R,∀ y ∈ Icc (-R) R,0 ≤ f x y)
    (hm : ∀ x ∈ Icc (-R) R,∀ y ∈ Icc (-R) R,
      (depth R x y:ℝ)^2*f x y ≤ (d:ℝ)^2*f a b) :
    i ∈ Icc (-R) R ∧ j ∈ Icc (-R) R ∧ f i j ≤ 4*f a b := by
  have hs : (d:ℝ) ≤ 2*(depth R i j:ℝ) := by exact_mod_cast hh
  have hi : i ∈ Icc (-R) R ∧ j ∈ Icc (-R) R := by
    rw [mem_Icc,mem_Icc]
    simp only [depth,abs_eq_max_neg] at hh
    omega
  refine ⟨hi.1,hi.2,?_⟩
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hm _ hi.1 _ hi.2,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hs 2)
    (h0 _ hi.1 _ hi.2)]

def window (f : ℤ → ℤ → ℝ) (R x y : ℤ) :=
  if x ∈ Icc (-R) R ∧ y ∈ Icc (-R) R then f x y else 0

lemma keep {f : ℤ → ℤ → ℝ} {R a b : ℤ} (hd : 4 ≤ depth R a b)
    (h0 : ∀ x ∈ Icc (-R) R,∀ y ∈ Icc (-R) R,0 ≤ f x y)
    (hs : ∀ x ∈ Ioo (-R) R,∀ y ∈ Ioo (-R) R,SubLevel f x y)
    (hm : ∀ x ∈ Icc (-R) R,∀ y ∈ Icc (-R) R,
      (depth R x y:ℝ)^2*f x y ≤ (depth R a b:ℝ)^2*f a b) :
    ∀ x y,16 * rho a b x y < (depth R a b:ℝ)^2 →
    SubLevel (fun i j => min (window f R i j) (4*f a b)) x y := by
  intro x y h
  have h₀ : 0 < depth R a b := by omega
  obtain ⟨hu,hv⟩ := interior h₀.le h
  have hh (i j : ℤ) (h₁ : |x-i| ≤ 1) (h₂ : |y-j| ≤ 1) :
      min (window f R i j) (4*f a b) = f i j := by
    have hl : depth R a b ≤ 2*depth R i j := by simp only [depth,abs_eq_max_neg] at *;omega
    obtain ⟨hi,hj,hf⟩ := hit h₀ hl h0 hm
    rw [window,ite_eq_left ⟨hi,hj⟩,min_eq_left hf]
  dsimp only [SubLevel]
  rw [hh x y (by simp [abs_eq_max_neg]) (by simp [abs_eq_max_neg]),hh (x+1) y (by simp [abs_eq_max_neg]) (by simp [abs_eq_max_neg]),
    hh x (y+1) (by simp [abs_eq_max_neg]) (by simp [abs_eq_max_neg]),hh x (y-1) (by simp [abs_eq_max_neg]) (by simp [abs_eq_max_neg]),
    hh (x-1) y (by simp [abs_eq_max_neg]) (by simp [abs_eq_max_neg])]
  apply hs
  · rw [mem_Ioo]; simp only [depth,abs_eq_max_neg] at *; omega
  · rw [mem_Ioo]; simp only [depth,abs_eq_max_neg] at *; omega

end Debye.Walk
