import DBRatioFKG
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The actual finite-volume real field

Sites carry real Lebesgue variables. Each bond is listed once, in either
orientation. At mesh a, take mass i = a² t + K * (# omitted neighbours
grounded at i) and activity i = λ exp(b_K/2) a^(2-d).
Positive mass and zero-boundary data are covered. There is no FKG claim
for the unpinned massless free quotient.
-/

open MeasureTheory Finset
noncomputable section
namespace Debye

structure RealBox (ι : Type*) where
  bonds : Finset (ι × ι)
  K : ℝ
  mass : ι → ℝ
  activity : ι → ℝ

namespace RealBox
variable {ι : Type*} [Fintype ι] (B : RealBox ι)

/-- The condition is imposed component by component, and follows in
particular from a positive mass on every site. -/
def Grounded : Prop :=
  0 < B.K ∧ (∀ i, 0 ≤ B.mass i) ∧
  ∀ S : Set ι, S.Nonempty → (∀ e ∈ B.bonds, e.1 ∈ S ↔ e.2 ∈ S) →
    ∃ i ∈ S, 0 < B.mass i

omit [Fintype ι] in
theorem positive_mass (hK : 0 < B.K) (hm : ∀ i, 0 < B.mass i) : B.Grounded := by
  refine ⟨hK, fun i => (hm i).le, ?_⟩
  rintro _ ⟨i, hi⟩ _
  exact ⟨i, hi, hm i⟩

def sqnorm (x : ι → ℝ) := ∑ i, (x i)^2

def q (x : ι → ℝ) : ℝ :=
  (∑ i, B.mass i * (x i)^2) + ∑ e ∈ B.bonds, B.K * (x e.1 - x e.2)^2

def phaseSum (x : ι → ℝ) : ℝ := ∑ i, B.activity i * Real.cos (x i)

def weight (x : ι → ℝ) : ℝ := Real.exp (B.phaseSum x - B.q x / 2)

def Z : ℝ := ∫ x, B.weight x
def law := tilt volume B.weight

lemma q_smul (c : ℝ) (x : ι → ℝ) : B.q (c • x) = c^2 * B.q x := by
  simp only [q, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · exact sum_congr rfl fun i _ => by ring

lemma sqnorm_smul (c : ℝ) (x : ι → ℝ) : sqnorm (c • x) = c^2 * sqnorm x := by
  simp only [sqnorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma sqnorm_nonneg (x : ι → ℝ) : 0 ≤ sqnorm x := sum_nonneg fun _ _ => sq_nonneg _

lemma sqnorm_ge (x : ι → ℝ) (i : ι) : (x i)^2 ≤ sqnorm x :=
  single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

lemma sqnorm_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < sqnorm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi) (sqnorm_ge x i)

lemma q_pos (h : B.Grounded) {x : ι → ℝ} (hx : x ≠ 0) : 0 < B.q x := by
  have hm : ∀ i, 0 ≤ B.mass i * (x i)^2 := fun i => mul_nonneg (h.2.1 i) (sq_nonneg _)
  have he : ∀ e : ι × ι, 0 ≤ B.K * (x e.1 - x e.2)^2 :=
    fun e => mul_nonneg h.1.le (sq_nonneg _)
  by_contra! ht
  have hm' := sum_nonneg (s := univ) (fun i _ => hm i)
  have he' := sum_nonneg (s := B.bonds) (fun i _ => he i)
  unfold q at ht
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j, hj, hj'⟩ := h.2.2 {i | x i ≠ 0} ⟨i, hi⟩ (by
    intro e hmem
    have h₁ := single_le_sum (s := B.bonds) (f := fun e => B.K * (x e.1 - x e.2)^2)
      (fun i _ => he i) hmem
    have h₂ : x e.1 = x e.2 := by
      by_contra h₃
      have h₄ := mul_pos h.1 (sq_pos_of_ne_zero (sub_ne_zero.mpr h₃))
      linarith
    simp only [Set.mem_ofPred_eq, h₂])
  have h₁ := single_le_sum (s := univ) (f := fun i => B.mass i * (x i)^2)
    (fun i _ => hm i) (mem_univ j)
  have h₂ := mul_pos hj' (sq_pos_of_ne_zero hj)
  linarith

lemma q_cont : Continuous B.q := by unfold q; fun_prop
lemma weight_cont : Continuous B.weight := by
  have := B.q_cont
  unfold weight phaseSum
  fun_prop

/-- No uniform lower spectral bound as the box grows is used here. -/
theorem coercive (h : B.Grounded) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * sqnorm x ≤ B.q x := by
  let S := {x : ι → ℝ | sqnorm x = 1}
  have hs : IsClosed S := isClosed_eq (by unfold sqnorm; fun_prop) continuous_const
  have hc : IsCompact S := by
    apply (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset hs
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hi := sqnorm_ge x i
    rw [show sqnorm x = 1 from hx] at hi
    constructor <;> nlinarith
  have hn (x : ι → ℝ) (hx : x ≠ 0) :
      (Real.sqrt (sqnorm x))⁻¹ • x ∈ S := by
    change sqnorm _ = 1
    rw [sqnorm_smul, inv_pow, Real.sq_sqrt (sqnorm_pos hx).le, inv_mul_cancel₀ (sqnorm_pos hx).ne']
  by_cases hS : S.Nonempty
  · obtain ⟨y, hy, hmin⟩ := hc.exists_isMinOn hS B.q_cont.continuousOn
    have hy' : y ≠ 0 := by
      intro h₀
      change sqnorm y = 1 at hy
      simp [h₀, sqnorm] at hy
    refine ⟨B.q y, B.q_pos h hy', fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, sqnorm, q]
    have hu : B.q y ≤ B.q ((Real.sqrt (sqnorm x))⁻¹ • x) := hmin (hn x hx)
    rwa [q_smul, inv_pow, Real.sq_sqrt (sqnorm_pos hx).le, ← div_eq_inv_mul,
      le_div_iff₀ (sqnorm_pos hx)] at hu
  · refine ⟨1, zero_lt_one, fun x => ?_⟩
    have hx : x = 0 := by by_contra hx; exact hS ⟨_, hn x hx⟩
    simp [hx,sqnorm,q]

/-- Min/max switching lowers the sum of two bond energies. -/
lemma bond_lattice (x y z t : ℝ) :
    (max x y - max z t)^2 + (min x y - min z t)^2 ≤ (x-z)^2 + (y-t)^2 := by
  rcases le_total x y with h|h <;> rcases le_total z t with k|k
  · rw [max_eq_right h, max_eq_right k, min_eq_left h, min_eq_left k, add_comm]
  · rw [max_eq_right h, max_eq_left k, min_eq_left h, min_eq_right k]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [max_eq_left h, max_eq_right k, min_eq_right h, min_eq_left k]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [max_eq_left h, max_eq_left k, min_eq_right h, min_eq_right k]

lemma site_lattice (F : ι → ℝ → ℝ) (x y : ι → ℝ) :
    (∑ i, F i ((x ⊔ y) i)) + (∑ i, F i ((x ⊓ y) i)) =
      (∑ i, F i (x i)) + (∑ i, F i (y i)) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change F i (max (x i) (y i)) + F i (min (x i) (y i)) = _
  rcases le_total (x i) (y i) with h|h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

theorem lattice_weight (hk : 0 ≤ B.K) : MTP B.weight := by
  intro x y
  have he : (∑ e ∈ B.bonds, B.K * ((x ⊔ y) e.1 - (x ⊔ y) e.2)^2) +
      (∑ e ∈ B.bonds, B.K * ((x ⊓ y) e.1 - (x ⊓ y) e.2)^2) ≤
      (∑ e ∈ B.bonds, B.K * (x e.1 - x e.2)^2) +
      (∑ e ∈ B.bonds, B.K * (y e.1 - y e.2)^2) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (bond_lattice _ _ _ _) hk
  have hm := site_lattice (fun i z => B.mass i * z^2) x y
  have hc := site_lattice (fun i z => B.activity i * Real.cos z) x y
  simp only [weight, ← Real.exp_add, Real.exp_le_exp, phaseSum, q]
  linarith only [he, hm, hc]

end RealBox
end Debye

