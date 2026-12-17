import DBRatioBase
import Mathlib.Algebra.QuadraticDiscriminant

/-! Real L² estimates, retaining integrability even when the proposed
bound is zero.  No extended-real division is required. -/
open MeasureTheory
noncomputable section
namespace Debye

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {A B : ℝ}

structure SqBound (μ : Measure Ω) (f : Ω → ℝ) (A : ℝ) : Prop where
  nn : 0 ≤ A
  mem : MemLp f 2 μ
  bound : (∫ x, f x ^ 2 ∂μ) ≤ A^2

namespace SqBound

theorem int (h : SqBound μ f A) : Integrable (fun x => f x ^ 2) μ :=
  (memLp_two_iff_integrable_sq h.mem.aestronglyMeasurable).mp h.mem

theorem cs (hf : SqBound μ f A) (hg : SqBound μ g B) :
    |∫ x,f x * g x ∂μ| ≤ A*B := by
  have hr : ∀ t : ℝ, 0 ≤ A^2*(t*t) + (2 * ∫ x,f x * g x ∂μ)*t + B^2 := by
    intro t
    have h1 := hf.int.mul_const (t*t)
    have h2 : Integrable (fun x => 2*(f x*g x)*t) μ :=
      ((hf.mem.integrable_mul hg.mem).const_mul 2).mul_const t
    have h12 : Integrable (fun x => f x ^ 2*(t*t) + 2*(f x*g x)*t) μ := h1.add h2
    have h3 : 0 ≤ ∫ x,(f x ^ 2*(t*t) + 2*(f x*g x)*t) + g x ^ 2 ∂μ :=
      integral_nonneg fun x => by rw [Pi.zero_apply]; nlinarith only [sq_nonneg (f x * t + g x)]
    rw [integral_add h12 hg.int,integral_add h1 h2,integral_mul_const,
      integral_mul_const,integral_const_mul] at h3
    simpa only [Pi.mul_apply] using h3.trans (add_le_add
      (add_le_add_left (mul_le_mul_of_nonneg_right hf.bound (mul_self_nonneg t)) _) hg.bound)
  have h := discrim_le_zero hr
  unfold discrim at h
  apply le_of_sq_le_sq _ (mul_nonneg hf.nn hg.nn)
  rw [sq_abs]
  linarith only [h]

theorem cs_abs (hf : SqBound μ f A) (hg : SqBound μ g B) :
    (∫ x, |f x| * |g x| ∂μ) ≤ A*B := by
  have hf' : SqBound μ (fun x => |f x|) A :=
    ⟨hf.nn,hf.mem.abs,by simpa only [sq_abs] using hf.bound⟩
  have hg' : SqBound μ (fun x => |g x|) B :=
    ⟨hg.nn,hg.mem.abs,by simpa only [sq_abs] using hg.bound⟩
  exact (le_abs_self _).trans (hf'.cs hg')

theorem one [IsProbabilityMeasure μ] : SqBound μ (fun _ => 1) 1 := by
  refine ⟨zero_le_one,memLp_const _,?_⟩
  simp

theorem first [IsProbabilityMeasure μ] (hf : SqBound μ f A) :
    |∫ x,f x ∂μ| ≤ A := by simpa using hf.cs one

theorem mono (hf : SqBound μ f A) (h : A ≤ B) : SqBound μ f B :=
  ⟨hf.nn.trans h,hf.mem,hf.bound.trans (pow_le_pow_left₀ hf.nn h 2)⟩

theorem triangle (hf : SqBound μ f A) (hg : SqBound μ g B) :
    SqBound μ (fun x => f x + g x) (A+B) := by
  refine ⟨add_nonneg hf.nn hg.nn,hf.mem.add hg.mem,?_⟩
  simp_rw [add_sq, mul_assoc (2:ℝ)]
  have h2 : Integrable (fun x => 2*(f x*g x)) μ := (hf.mem.integrable_mul hg.mem).const_mul 2
  have h12 : Integrable (fun x => f x ^ 2 + 2*(f x*g x)) μ := hf.int.add h2
  rw [integral_add h12 hg.int,integral_add hf.int h2,integral_const_mul]
  exact add_le_add (add_le_add hf.bound (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hf.cs hg)) (by norm_num))) hg.bound

theorem product (hf : SqBound μ (fun x => f x ^ 2) (A^2))
    (hg : SqBound μ (fun x => g x ^ 2) (B^2)) (h1 : 0 ≤ A) (h2 : 0 ≤ B)
    (hfg : AEStronglyMeasurable (fun x => f x * g x) μ) :
    SqBound μ (fun x => f x * g x) (A*B) := by
  refine ⟨mul_nonneg h1 h2,(memLp_two_iff_integrable_sq hfg).mpr ?_,?_⟩
  · simp_rw [mul_pow]
    exact hf.mem.integrable_mul hg.mem
  simp_rw [mul_pow]
  exact (le_abs_self _).trans (hf.cs hg)

end SqBound
end Debye
