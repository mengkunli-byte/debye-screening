import DBZoneBudget

/-! Unnormalized, two-sided partition-function comparison for pinned
crossings. The product of the positive and negative activities cancels
the pinned exterior's constant contribution identically. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox

lemma int_quad {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F G H : Ω → ℝ}
    (hf : Integrable F μ) (hg : Integrable G μ) (hh : Integrable H μ)
    {C : ℝ} (hc : 0 < C) (hc' : (∫ x,H x ∂μ) ≤ C)
    (ht : ∀ r s : ℝ, ∀ x, 2*r*s*F x ≤ s^2*G x + r^2*H x) :
    (∫ x,F x ∂μ)^2 ≤ (∫ x,G x ∂μ)*C := by
  let r := ∫ x,F x ∂μ
  have ha := integral_mono (hf.const_mul (2*r*C))
    ((hg.const_mul (C^2)).add (hh.const_mul (r^2))) (ht r C)
  simp only [Pi.add_apply,integral_add (hg.const_mul (C^2)) (hh.const_mul (r^2)),integral_const_mul] at ha
  apply le_of_mul_le_mul_left _ hc
  unfold r at ha
  linarith only [ha, mul_le_mul_of_nonneg_left hc' (sq_nonneg (∫ x,F x ∂μ))]

variable {ι : Type} [Fintype ι] (B : RealBox ι) (I : ι → Prop)

def emptyAct (B : RealBox ι) := { B with activity := 0 }
def negAct (B : RealBox ι) := { B with activity := -B.activity }
def wallZ := ∫ u,B.slice I 0 u

def Reciprocal (L : ℝ) : Prop :=
  B.wallZ I * B.negAct.wallZ I ≤ L * (B.emptyAct.wallZ I)^2

theorem pinned_prob (h : B.Grounded) : IsProbabilityMeasure (B.pinned I) :=
  tilt_prob (fun _ => (B.weight_pos _).le) (B.slice_int I h 0) (B.slice_pos I h 0)

lemma wallZ_gt (h : B.Grounded) : 0 < B.wallZ I := B.slice_pos I h 0

lemma cancelAct (u : InPatch I) :
    B.slice I 0 u * B.negAct.slice I 0 u = (B.emptyAct.slice I 0 u)^2 := by
  simp only [slice,weight,q,phaseSum,negAct,emptyAct,Pi.neg_apply,Pi.zero_apply,
    neg_mul,zero_mul,sum_neg_distrib,sum_const_zero]
  rw [sq,←Real.exp_add,←Real.exp_add]
  congr 1
  ring

theorem pin_transfer (h : B.Grounded) {L : ℝ} (hl : B.Reciprocal I L)
    {f : InPatch I → ℝ} (hf : Measurable f) (hb : ∀ u,0 ≤ f u ∧ f u ≤ 1) :
    (∫ u,f u ∂B.emptyAct.pinned I)^2 ≤ L*(∫ u,f u ∂B.pinned I) := by
  have hp u : |f u| ≤ 1 := by rw [abs_of_nonneg (hb u).1]; exact (hb u).2
  let G := B.emptyAct
  let M := B.negAct
  let U := ∫ u, G.slice I 0 u * f u
  let V := ∫ u, B.slice I 0 u * f u
  have hv : 0 ≤ V := integral_nonneg fun u => mul_nonneg (B.weight_pos _).le (hb u).1
  have hj : U^2 ≤ V*M.wallZ I := by
    apply int_quad (F:=fun u => G.slice I 0 u * f u)
      (G:=fun u => B.slice I 0 u * f u) (H:=M.slice I 0)
      (bounded_product (G.slice_int I h 0) hf hp)
      (bounded_product (B.slice_int I h 0) hf hp) (M.slice_int I h 0)
      (M.wallZ_gt I h) le_rfl
    intro r s u
    have hc : 2*r*s*G.slice I 0 u ≤ s^2*B.slice I 0 u + r^2*M.slice I 0 u := by
      apply le_of_mul_le_mul_left _ (show 0 < B.slice I 0 u from B.weight_pos _)
      have he : B.slice I 0 u * M.slice I 0 u = (G.slice I 0 u)^2 := B.cancelAct I u
      nlinarith only [sq_nonneg (s*B.slice I 0 u-r*G.slice I 0 u),
        congrArg (fun a => r^2*a) he]
    have he : 0 ≤ M.slice I 0 u := (M.weight_pos _).le
    linarith only [mul_le_mul_of_nonneg_right hc (hb u).1,
      mul_le_of_le_one_right (show 0 ≤ r^2*M.slice I 0 u by positivity) (hb u).2]
  rw [B.pinned_eval,B.emptyAct.pinned_eval]
  change (U/G.wallZ I)^2 ≤ L*(V/B.wallZ I)
  rw [div_pow, ←mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos (G.wallZ_gt I h)) (B.wallZ_gt I h)]
  have hw : B.wallZ I*M.wallZ I ≤ L*(G.wallZ I)^2 := hl
  linarith only [mul_le_mul_of_nonneg_left hw hv,
    mul_le_mul_of_nonneg_right hj (B.wallZ_gt I h).le]

end Debye.RealBox
