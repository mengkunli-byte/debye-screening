import DBRatioBase
import Mathlib.Data.Nat.Choose.Central

/-! Elementary nearest-neighbour heat kernel.  No local CLT input. -/
open Finset
noncomputable section
namespace Debye.Walk

lemma centre (n : ℕ) :
    ((n:ℝ)+1) * (n.centralBinom:ℝ)^2 ≤ (4:ℝ)^(2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ((n:ℝ) + 1) * ((n + 1).centralBinom:ℝ) =
        2 * (2 * (n:ℝ)+1) * (n.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [Nat.cast_succ,Nat.mul_succ,pow_add]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n:ℝ)+1)^2)
    rw [mul_left_comm,←mul_pow,e]
    have hp : 0 ≤ (3 * (n:ℝ)+2)*(n.centralBinom:ℝ)^2 := by positivity
    linarith only [mul_le_mul_of_nonneg_left ih (sq_nonneg ((n:ℝ)+1)),hp]

def bin (n : ℕ) (g : ℕ → ℝ) := ∑ i ∈ range (n+1), (n.choose i:ℝ) * g i

lemma bin_step (n : ℕ) (g : ℕ → ℝ) :
    bin (n+1) g = bin n (fun i => g (i+1)) + bin n g := by
  unfold bin
  rw [sum_range_succ' _ (n+1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add,add_mul,
    sum_add_distrib,add_assoc]
  congr 1
  rw [sum_range_succ _ n,sum_range_succ' (fun i => (n.choose i:ℝ)*g i) n]
  simp

lemma bin_add (n : ℕ) (g h : ℕ → ℝ) :
    bin n (fun i => g i+h i) = bin n g + bin n h := by
  simp [bin,mul_add,sum_add_distrib]

def numerator (f : ℤ → ℤ → ℝ) (n : ℕ) (x y : ℤ) :=
  bin n (fun i => bin n (fun j => f (x + i + j - n) (y + i - j)))

def heat (f : ℤ → ℤ → ℝ) (n : ℕ) (x y : ℤ) := numerator f n x y / 4^n

@[simp] lemma start (f : ℤ → ℤ → ℝ) (x y : ℤ) : heat f 0 x y = f x y := by
  simp [heat,numerator,bin]

lemma step (f : ℤ → ℤ → ℝ) (n : ℕ) (x y : ℤ) :
    4*heat f (n+1) x y =
      heat f n (x+1) y + heat f n x (y+1) + heat f n x (y-1) + heat f n (x-1) y := by
  have he : numerator f (n+1) x y =
      numerator f n (x+1) y + numerator f n x (y+1) +
      (numerator f n x (y-1) + numerator f n (x-1) y) := by
    unfold numerator
    simp only [bin_step,bin_add,Nat.cast_add,Nat.cast_one]
    congr 1 <;> congr 1 <;> congr 1 <;> ext i <;> congr 1 <;> ext j <;>
      congr 1 <;> omega
  unfold heat
  rw [he,pow_succ]
  ring

lemma nonneg {f : ℤ → ℤ → ℝ} (h : ∀ x y,0 ≤ f x y) (n : ℕ) (x y : ℤ) :
    0 ≤ heat f n x y := by
  unfold heat numerator bin
  exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (by positivity)
    (sum_nonneg fun j _ => mul_nonneg (by positivity) (h _ _))) (by positivity)

end Debye.Walk
