import Mathlib.Analysis.Calculus.ContDiff.Operations
import DBBase
import DebyeOS
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

/-! Reflection form for the actual cylinder coordinates of Debye.Law.
The measurable space of a screen is the cylinder sigma algebra. -/
open MeasureTheory
open scoped ContDiff ComplexConjugate
noncomputable section
namespace Debye.OS
abbrev Screen := Test → ℝ
abbrev Functional := Screen → ℂ

def up (t : ℝ) (f : Test) : Test := by
  let e : Plane ≃ₜ Plane :=
    { toFun := fun x => (x.1, x.2 - t)
      invFun := fun x => (x.1, x.2 + t)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨fun x => f.1 (x.1, x.2 - t), f.2.1.comp (f := fun x : Plane => (x.1, x.2 - t))
    (by fun_prop), f.2.2.comp_homeomorph e⟩

def flipTest (f : Test) : Test := by
  let e : Plane ≃ₜ Plane :=
    { toFun := fun x => (x.1, -x.2)
      invFun := fun x => (x.1, -x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨fun x => f.1 (x.1, -x.2), f.2.1.comp (f := fun x : Plane => (x.1, -x.2))
    (by fun_prop), f.2.2.comp_homeomorph e⟩

def shift (t : ℝ) (h : Screen) : Screen := fun f => h (up t f)
def reflect (h : Screen) : Screen := fun f => h (flipTest f)

def InFuture (f : Test) : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ x : Plane, x.2 ≤ δ → f.1 x = 0

/-- Finite-dimensional bounded continuous observables strictly in positive time. -/
def Cylinder (F : Functional) : Prop :=
  ∃ (I : Type) (_ : Finite I) (p : I → Test) (g : (I → ℝ) → ℂ),
    (∀ i, InFuture (p i)) ∧ Continuous g ∧ (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) ∧
      ∀ h, F h = g (fun i => h (p i))

def bracket (μ : Law) (F G : Functional) : ℂ :=
  ∫ a, conj (F (reflect a.1)) * G a.1 ∂μ

def RP (μ : Law) : Prop := ∀ F, Cylinder F →
  0 ≤ (bracket μ F F).re ∧ (bracket μ F F).im = 0

def Stationary (μ : Law) : Prop := ∀ t : ℝ, μ.map (fun a => shift t a.1) = μ.map Prod.fst

@[simp] theorem shift_zero (u : Screen) : shift 0 u = u := by
  ext f
  have hz : up 0 f = f := by ext x; simp [up]
  exact congrArg u hz

theorem shift_add (s t : ℝ) (u : Screen) : shift (s+t) u = shift s (shift t u) := by
  ext f
  apply congrArg u
  ext x
  simp only [up]; rw [show x.2 - (s+t) = x.2 - t - s by ring]

theorem flip_shift (s : ℝ) (u : Screen) :
    reflect (shift s u) = shift (-s) (reflect u) := by
  ext f
  apply congrArg u
  ext x
  simp only [up,flipTest]; rw [show -(x.2-s) = -x.2 - -s by ring]

theorem measurable_shift (s : ℝ) : Measurable (shift s) :=
  Measurable.of_eval fun f => measurable_pi_apply (up s f)

theorem measurable_reflect : Measurable reflect :=
  Measurable.of_eval fun f => measurable_pi_apply (flipTest f)

variable {F G : Functional} {μ : Law}

theorem Cylinder.measurable (hF : Cylinder F) : Measurable F := by
  obtain ⟨I,hI,p,g,_,hg,_,hfg⟩ := hF
  let _ := Fintype.ofFinite I
  rw [funext hfg]
  exact hg.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (p i))

theorem Cylinder.bdd (hF : Cylinder F) : ∃ C : ℝ, ∀ h, ‖F h‖ ≤ C := by
  obtain ⟨I,hI,p,g,_,_,⟨C,hC⟩,hfg⟩ := hF
  exact ⟨C,fun h => by rw [hfg]; apply hC⟩

theorem Cylinder.translated (hF : Cylinder F) (t : ℝ) (ht : 0 ≤ t) :
    Cylinder (F ∘ shift t) := by
  obtain ⟨I,hI,p,g,hp,hg,hC,hfg⟩ := hF
  refine ⟨I,hI,fun i => up t (p i),g,?_,hg,hC,fun h => hfg (shift t h)⟩
  intro i
  obtain ⟨δ,hδ,hs⟩ := hp i
  exact ⟨δ,hδ,fun x hx => hs (x.1, x.2 - t) (by dsimp; linarith)⟩

theorem Cylinder.sub_smul (hF : Cylinder F) (hG : Cylinder G) (z : ℂ) :
    Cylinder (fun h => F h - z * G h) := by
  obtain ⟨I,hI,p,f,hp,hf,⟨A,hA⟩,he⟩ := hF
  obtain ⟨J,hJ,q,g,hq,hg,⟨B,hB⟩,he'⟩ := hG
  refine ⟨I ⊕ J,inferInstance, Sum.elim p q,
    fun u => f (u ∘ Sum.inl) - z * g (u ∘ Sum.inr),?_,?_,?_,?_⟩
  · intro i; cases i with
    | inl i => exact hp i
    | inr j => exact hq j
  · exact (hf.comp (continuous_pi fun i => continuous_apply _)).sub
      (continuous_const.mul (hg.comp (continuous_pi fun j => continuous_apply _)))
  · exact ⟨A + ‖z‖ * B, fun u => (norm_sub_le _ _).trans
      (add_le_add (hA _) (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)))⟩
  · intro h; dsimp only; rw [he,he']; rfl

end Debye.OS
