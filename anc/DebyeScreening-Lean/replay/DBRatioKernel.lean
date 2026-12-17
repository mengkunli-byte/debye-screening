import DBRatioBase
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Real positive kernels for the double-replica argument. No lattice
    approximation, differentiation of a partition function or Fourier
    inversion is used in the precision comparison. -/
open Finset Filter
open scoped Topology
namespace Debye

def KernelPSD {Ω : Type*} (K : Ω → Ω → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Ω) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * K (x i) (x j)

namespace KernelPSD
variable {Ω : Type*} {K L : Ω → Ω → ℝ}

theorem one : KernelPSD (fun (_ _ : Ω) => 1) := by
  intro n x c
  simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_self_nonneg _

theorem add (h : KernelPSD K) (l : KernelPSD L) : KernelPSD (fun u v => K u v + L u v) := by
  intro n x c
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_nonneg (h n x c) (l n x c)

theorem scale (h : KernelPSD K) {a : ℝ} (ha : 0 ≤ a) :
    KernelPSD (fun u v => a * K u v) := by
  intro n x c
  convert mul_nonneg ha (h n x c) using 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem diag (h : KernelPSD K) (f : Ω → ℝ) :
    KernelPSD (fun u v => K u v * (f u * f v)) := by
  intro n x c
  convert h n x (fun i => c i * f (x i)) using 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem series {A : ℕ → Ω → Ω → ℝ} (h : ∀ n, KernelPSD (A n))
    (hs : ∀ u v, HasSum (fun n => A n u v) (K u v)) : KernelPSD K := by
  intro n x c
  have lim : Tendsto (fun m => ∑ i, ∑ j, c i * c j * (∑ k ∈ range m, A k (x i) (x j)))
      atTop (𝓝 (∑ i, ∑ j, c i * c j * K (x i) (x j))) := by
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      tendsto_const_nhds.mul (hs (x i) (x j)).tendsto_sum_nat
  apply ge_of_tendsto' lim
  intro m
  simp only [Finset.mul_sum]
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun k _ => h k n x c

theorem mul_exp (h : KernelPSD K) {b : ℝ} (hb : 0 ≤ b) (f : Ω → ℝ) :
    KernelPSD (fun u v => K u v * Real.exp (b * f u * f v)) := by
  apply series (A := fun k u v => K u v * ((b * f u * f v) ^ k / k.factorial))
  · intro k
    have h' := (h.diag fun u => f u ^ k).scale (show 0 ≤ b ^ k / (k.factorial : ℝ) by positivity)
    convert h' using 1
    funext u v
    simp only [mul_pow]
    ring
  · intro u v
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (b * f u * f v)).mul_left (K u v)

theorem mul_exp_diff (h : KernelPSD K) {b : ℝ} (hb : 0 ≤ b) (f : Ω → ℝ) :
    KernelPSD (fun u v => K u v * (Real.exp (b * f u * f v) -
        Real.exp (-(b * f u * f v)))) := by
  apply series (A := fun k u v => K u v *
    ((b * f u * f v) ^ k / k.factorial - (-(b * f u * f v)) ^ k / k.factorial))
  · intro k
    have hk : 0 ≤ 1 - (-1 : ℝ)^k := by
      rcases neg_one_pow_eq_or ℝ k with e | e <;> rw [e] <;> norm_num
    have h' := (h.diag fun u => f u ^ k).scale
      (show 0 ≤ (1 - (-1 : ℝ)^k) * b ^ k / (k.factorial : ℝ) by positivity)
    convert h' using 1
    funext u v
    rw [neg_eq_neg_one_mul (b * f u * f v)]
    simp only [mul_pow]
    ring
  · intro u v
    rw [Real.exp_eq_exp_ℝ]
    exact ((NormedSpace.expSeries_div_hasSum_exp (b * f u * f v)).sub
      (NormedSpace.expSeries_div_hasSum_exp (-(b * f u * f v)))).mul_left (K u v)

theorem precision (h : KernelPSD K) {s : ℝ} (hs : 0 ≤ s) (f : Ω → ℝ) :
    KernelPSD (fun u v => K u v * (Real.exp (-s * (f u - f v)^2) -
        Real.exp (-s * (f u + f v)^2))) := by
  have h' := (h.diag fun u => Real.exp (-s * (f u)^2)).mul_exp_diff
    (show 0 ≤ 2 * s by positivity) f
  convert h' using 1
  funext u v
  rw [mul_assoc]
  congr 1
  rw [mul_sub, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2 <;> ring

theorem cosine (q : Ω → ℝ) {ι : Type*} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (p : ι → Ω → ℝ) (t : Finset ι) :
    KernelPSD (fun u v =>
      Real.exp (-q u) * Real.exp (-q v) *
      Real.exp (∑ i ∈ t, 2 * a i * Real.cos (p i u) * Real.cos (p i v))) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using (one (Ω := Ω)).diag (fun u => Real.exp (-q u))
  | @insert i t hi ih =>
    have A := ih.mul_exp (show 0 ≤ 2 * a i by exact mul_nonneg (by norm_num) (ha i))
      (fun u => Real.cos (p i u))
    convert A using 1
    funext u v
    rw [Finset.sum_insert hi, add_comm, Real.exp_add]
    simp only [mul_assoc]

end KernelPSD
end Debye
