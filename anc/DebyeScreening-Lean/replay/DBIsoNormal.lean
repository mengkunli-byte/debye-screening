import DBKolmogorov
import DBProbe
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Isonormal process on an arbitrary real inner-product space

All finite Gaussian vectors are made by ordinary finite-dimensional
pushforward. Degenerate covariances and repeated probes are allowed.
No Gaussian process existence hypothesis enters the construction. -/
open MeasureTheory Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Debye.Iso

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Matches (s : Finset H) (μ : Measure (s → ℝ)) : Prop :=
  ∀ (I : Type) [Fintype I] (v : I → s) (a : I → ℝ),
    (∫ z, phase (∑ i, a i * z (v i)) ∂μ) =
      (Real.exp (-(‖∑ i, a i • (v i).val‖ ^ 2)/2) : ℂ)

lemma finite (s : Finset H) :
    ∃ μ : Measure (s → ℝ), IsProbabilityMeasure μ ∧ Matches s μ := by
  let V := Submodule.span ℝ (s : Set H)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let w (u : s) : V := ⟨u.val,Submodule.mem_span_of_mem u.property⟩
  let p (x : V) (u : s) := ⟪x,w u⟫
  have hm : Measurable p := (show Continuous p by unfold p; fun_prop).measurable
  refine ⟨(stdGaussian V).map p,
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,?_⟩
  intro I _ v a
  have ht : Continuous (fun z : s → ℝ => phase (∑ i, a i * z (v i))) := by
    unfold phase; fun_prop
  rw [integral_map hm.aemeasurable ht.aestronglyMeasurable]
  let y := ∑ i, a i • w (v i)
  have hn : ‖y‖ = ‖∑ i, a i • (v i).val‖ := by
    rw [show ‖y‖ = ‖(y:H)‖ from rfl,show y = _ from rfl,Submodule.coe_sum]
    simp [w]
  have he := charFun_stdGaussian y
  rw [charFun_apply,hn] at he
  convert he using 1
  · apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp [phase,y,p,inner_sum,real_inner_smul_right,mul_comm Complex.I]
  · simp

lemma pi_dual {I : Type} [Fintype I] [DecidableEq I] (L : StrongDual ℝ (I → ℝ)) (x : I → ℝ) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : Pi.single i (x i) = x i • (Pi.single i 1 : I → ℝ) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [he,map_smul,smul_eq_mul,mul_comm]

lemma projective (P : ∀ s : Finset H, Measure (s → ℝ)) [∀ s, IsProbabilityMeasure (P s)]
    (hp : ∀ s, Matches s (P s)) : IsProjectiveMeasureFamily (α:=fun _ => ℝ) P := by
  intro s t h
  let j (i : t) : s := ⟨i.val,h i.property⟩
  have hm := Finset.measurable_restrict₂ (X:=fun _ : H => ℝ) h
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_apply,charFunDual_apply,
    integral_map hm.aemeasurable (by fun_prop)]
  let a (i : t) := L (Pi.single i 1)
  have he (x : t → ℝ) : Complex.exp (↑(L x)*Complex.I) = phase (∑ i, a i * x i) := by
    rw [pi_dual,phase,mul_comm]
  simp only [he]
  exact (hp t t id a).trans (hp s t j a).symm

def White (μ : Measure (H → ℝ)) : Prop :=
  ∀ (I : Type) [Fintype I] (v : I → H) (a : I → ℝ),
    (∫ z, phase (∑ i, a i * z (v i)) ∂μ) =
      (Real.exp (-(‖∑ i, a i • v i‖ ^ 2)/2) : ℂ)

theorem white_exists (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∃ μ : Measure (H → ℝ), IsProbabilityMeasure μ ∧ White μ := by
  choose P hP hmatch using (finite (H:=H))
  obtain ⟨μ,hμ,hl⟩ := Extension.extension (projective P hmatch)
  refine ⟨μ,hμ,?_⟩
  intro I _ v a
  let s := Finset.univ.image v
  let j (i : I) : s := ⟨v i,Finset.mem_image_of_mem v (Finset.mem_univ i)⟩
  have ht : Continuous (fun z : s → ℝ => phase (∑ i, a i * z (j i))) := by
    unfold phase; fun_prop
  have he := hmatch s I j a
  rw [← hl s,integral_map (Finset.measurable_restrict s).aemeasurable
    ht.aestronglyMeasurable] at he
  exact he

end Debye.Iso
