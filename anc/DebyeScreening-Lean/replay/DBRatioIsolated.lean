import DBRatioRestoreRisk
import DBWindBox
import DBRatioScale
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Pins
open Grid RealBox


variable {ι ν : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ν] [Fintype ν]
  {I : Finset ι} {A B : RealBox ι} {X : RealBox ν}

lemma Split.full_integral (h : Split B I Iᶜ) {F : (ι → ℝ) → ℝ}
    (hf : ∀ x y,(∀ j ∈ I,x j=y j) → F x=F y)
    (hi : Integrable (fun x => B.weight x * F x)) :
    (∫ x, B.weight x * F x) * B.weight 0 =
      (∫ v, B.weight (put I v) * F (put I v)) * Pins.fibre B Iᶜ 0 := by
  have hh (v : I → ℝ) (u : ↥(Iᶜ : Finset ι) → ℝ) : B.weight (put I v + put Iᶜ u) *
      F (put I v + put Iᶜ u) * B.weight 0 =
      B.weight (put I v)*F (put I v) * B.weight (put Iᶜ u) := by
    have hx : F (put I v + put Iᶜ u) = F (put I v) :=
      hf _ _ fun _ hm => by simp [put_not u (disjoint_left.mp h.dis hm)]
    rw [hx,mul_right_comm,h.weight]
    ring
  rw [←(release_pair I hi).2,←integral_mul_const]
  simp_rw [←integral_mul_const,hh]
  simp_rw [integral_const_mul]
  rw [integral_mul_const]
  simp only [Pins.fibre,zero_add,integral_mul_const]

lemma Split.eval (h : Split B I Iᶜ) (hg : B.Grounded) (ha : ∀ i,0≤B.activity i)
    {F : (ι → ℝ) → ℝ} (hf : ∀ x y,(∀ j ∈ I,x j=y j) → F x=F y)
    (hi : Integrable (fun x => B.weight x * F x)) :
    (∫ x, F x ∂B.law) = Pins.probe B I F := by
  have hp := ((admits_all hg Iᶜ).pos ha 0).ne'
  have he := h.fibre (admits_all hg _) ha
  rw [show I ∪ Iᶜ = univ by ext; simp, fibre_all] at he
  rw [B.eval,Pins.probe,←mul_div_mul_right _ _ (B.weight_pos 0).ne',
    h.full_integral hf hi,he,mul_div_mul_right _ _ hp]

lemma Reindex.probe_renamed (e : ν ↪ ι) (c : ℝ) (hc : c ≠ 0)
    (hw : ∀ x,B.weight (send e x) = c * X.weight x) (F : (ι → ℝ) → ℝ) :
    probe B (univ.map e) F = ∫ x,F (send e x) ∂X.law := by
  rw [probe,integral e univ (fun x => B.weight x * F x),fibre_eq,X.eval]
  simp_rw [hw,mul_assoc,integral_const_mul]
  rw [mul_div_mul_left _ _ hc,released (fun x => X.weight x * F (send e x)), released X.weight]
  rfl

end Debye.Pins
