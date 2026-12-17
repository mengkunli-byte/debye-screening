import DBOSBridge
import DBHilbertSpec
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Algebraic reflection form on the full pre-Hilbert space of cylinders
Positivity of the complex quadratic form forces the Hermitian identity;
no reflection symmetry is needed here as an extra input. -/
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Debye.OS

theorem cylinder_const (z : ℂ) : Cylinder (fun _ => z) :=
  ⟨Empty, inferInstance, Empty.elim, fun _ => z, fun i => i.elim,
   continuous_const, ⟨‖z‖,fun _ => le_rfl⟩,fun _ => rfl⟩

def cylinderSpace : Submodule ℂ Functional where
  carrier := {F | Cylinder F}
  zero_mem' := cylinder_const 0
  add_mem' := by
    intro F G hF hG
    change Cylinder F at hF
    change Cylinder G at hG
    simpa [Pi.add_def] using hF.sub_smul hG (-1)
  smul_mem' := by
    intro c F hF
    change Cylinder F at hF
    simpa [Pi.smul_def] using (cylinder_const 0).sub_smul hF (-c)

abbrev Pre := ↥cylinderSpace

variable {μ : Law} [IsProbabilityMeasure μ] {F G H : Functional}

theorem bracket_sum_left (μ : Law) [IsProbabilityMeasure μ]
    (hf : Cylinder F) (hg : Cylinder G) (hh : Cylinder H) :
    bracket μ (F+G) H = bracket μ F H + bracket μ G H := by
  simp only [bracket, Pi.add_apply, map_add, add_mul]
  exact integral_add (integrable_pair μ hf hh) (integrable_pair μ hg hh)

theorem bracket_sum_right (μ : Law) [IsProbabilityMeasure μ]
    (hf : Cylinder F) (hg : Cylinder G) (hh : Cylinder H) :
    bracket μ F (G+H) = bracket μ F G + bracket μ F H := by
  simp only [bracket, Pi.add_apply, mul_add]
  exact integral_add (integrable_pair μ hf hg) (integrable_pair μ hf hh)

theorem bracket_scale_left (μ : Law) (F G : Functional) (z : ℂ) :
    bracket μ (z • F) G = conj z * bracket μ F G := by
  simp only [bracket, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  exact integral_const_mul _ _

theorem bracket_scale_right (μ : Law) (F G : Functional) (z : ℂ) :
    bracket μ F (z • G) = z * bracket μ F G := by
  unfold bracket
  rw [← integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm z]

theorem hermitian_of_rp (hp : RP μ) (hf : Cylinder F) (hg : Cylinder G) :
    conj (bracket μ G F) = bracket μ F G := by
  have h (z : ℂ) : (bracket μ F F + z * bracket μ F G +
      (conj z * bracket μ G F + conj z * (z * bracket μ G G))).im = 0 := by
    have hs : Cylinder (z • G) := cylinderSpace.smul_mem z (show G ∈ cylinderSpace from hg)
    have ht : Cylinder (F + z • G) := cylinderSpace.add_mem hf hs
    have hi := (hp _ ht).2
    rw [bracket_sum_left μ hf hs ht, bracket_sum_right μ hf hf hs,
        bracket_sum_right μ hs hf hs, bracket_scale_right, bracket_scale_left,
        bracket_scale_left, bracket_scale_right] at hi
    exact hi
  have h1 := h 1
  have hI := h Complex.I
  simp [Complex.mul_im, Complex.mul_re, (hp _ hf).2, (hp _ hg).2] at h1 hI
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

@[instance_reducible] def reflectedCore (hp : RP μ) : PreInnerProductSpace.Core ℂ Pre where
  inner F G := bracket μ F.1 G.1
  conj_inner_symm x y := hermitian_of_rp hp x.2 y.2
  re_inner_nonneg x := (hp _ x.2).1
  add_left x y z := bracket_sum_left μ x.2 y.2 z.2
  smul_left x y r := bracket_scale_left μ x.1 y.1 r

end Debye.OS
