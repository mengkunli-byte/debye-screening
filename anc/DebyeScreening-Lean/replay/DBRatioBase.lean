import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Positive association and covariance for genuine real random fields

This file imposes no discreteness on the sample space. In particular a field
on a finite lattice has the continuous sample space `ι → ℝ`. All uses of
Bochner linearity below include explicit moment hypotheses.
-/
open MeasureTheory
noncomputable section
namespace Debye

variable {Ω : Type*} [MeasurableSpace Ω]

def covar (μ : Measure Ω) (f g : Ω → ℝ) : ℝ :=
  (∫ ω, f ω * g ω ∂μ) - (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ)

def PosAssoc [Preorder Ω] (μ : Measure Ω) : Prop :=
  ∀ f g : Ω → ℝ, Monotone f → Monotone g →
    Integrable f μ → Integrable g μ → Integrable (f*g) μ → 0 ≤ covar μ f g

theorem covar_comm (μ : Measure Ω) (f g : Ω → ℝ) :
    covar μ f g = covar μ g f := by
  unfold covar
  simp_rw [mul_comm (f _) (g _), mul_comm (∫ ω, f ω ∂μ)]

variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g h : Ω → ℝ}

theorem covar_add (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    covar μ (f+h) g = covar μ f g + covar μ h g := by
  simp only [covar, Pi.add_apply, add_mul]
  rw [integral_add (f := fun x => f x * g x) (g := fun x => h x * g x) (hf.integrable_mul hg) (hh.integrable_mul hg),
    integral_add (hf.integrable (by norm_num)) (hh.integrable (by norm_num))]
  ring

theorem covar_sub (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    covar μ (f-h) g = covar μ f g - covar μ h g := by
  simp only [covar, Pi.sub_apply, sub_mul]
  rw [integral_sub (f := fun x => f x * g x) (g := fun x => h x * g x) (hf.integrable_mul hg) (hh.integrable_mul hg),
    integral_sub (hf.integrable (by norm_num)) (hh.integrable (by norm_num))]
  ring

theorem covar_add₂ (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    covar μ f (g+h) = covar μ f g + covar μ f h := by
  rw [covar_comm, covar_add hg hf hh, covar_comm μ g, covar_comm μ h]

theorem covar_sub₂ (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    covar μ f (g-h) = covar μ f g - covar μ f h := by
  rw [covar_comm, covar_sub hg hf hh, covar_comm μ g, covar_comm μ h]

theorem PosAssoc.sq [Preorder Ω] (h : PosAssoc μ) (mf : Monotone f) (mg : Monotone g)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : 0 ≤ covar μ f g :=
  h _ _ mf mg (hf.integrable (by norm_num)) (hg.integrable (by norm_num))
    (hf.integrable_mul hg)

/-- Newman's two-sided covariance estimate under increasing envelopes. -/
theorem PosAssoc.envelope [Preorder Ω] (h : PosAssoc μ)
    {U V X Y : Ω → ℝ}
    (iU : MemLp U 2 μ) (iV : MemLp V 2 μ) (iX : MemLp X 2 μ) (iY : MemLp Y 2 μ)
    (hU : Monotone (U + X)) (hu : Monotone (U - X))
    (hV : Monotone (V + Y)) (hv : Monotone (V - Y)) :
    |covar μ X Y| ≤ covar μ U V := by
  have h₁ := h.sq hU hV (iU.add iX) (iV.add iY)
  have h₂ := h.sq hu hv (iU.sub iX) (iV.sub iY)
  have h₃ := h.sq hU hv (iU.add iX) (iV.sub iY)
  have h₄ := h.sq hu hV (iU.sub iX) (iV.add iY)
  rw [covar_add iU (iV.add iY) iX, covar_add₂ iU iV iY, covar_add₂ iX iV iY] at h₁
  rw [covar_sub iU (iV.sub iY) iX, covar_sub₂ iU iV iY, covar_sub₂ iX iV iY] at h₂
  rw [covar_add iU (iV.sub iY) iX, covar_sub₂ iU iV iY, covar_sub₂ iX iV iY] at h₃
  rw [covar_sub iU (iV.add iY) iX, covar_add₂ iU iV iY, covar_add₂ iX iV iY] at h₄
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Debye

