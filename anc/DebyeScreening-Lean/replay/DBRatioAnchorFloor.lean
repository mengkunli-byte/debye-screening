import DBRatioAnchorFold
import DBRatioAnchorJump

/-! First real insertion.  Only the incoming patch needs an angle:
after selecting one representative its contribution is bounded from
below by integration against the original quotient probability law. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins RealBox Shell
open scoped Classical
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}

variable {p : Site n} {I : Finset (Site n)}


theorem initial_floor (u : RingBox P c R N) (h : Admits (box n d A 0 .N) P.points)
    (p : Site n) (hd : 0<d) (ha : 0≤A) (hx : ∀ i∈X,rangeOf c i ≤ N) (hx' : X.Nonempty)
    {a : Heights n} {C L : ℝ} (hC : 0 < C)
    (ho : PhaseWindow a C L (oldZ (box n d A 0 .N) P.points))
    (hn : PhaseWindow a C L (newZ (box n d A 0 .N) P.points X)) :
    floorCost (box n d A 0 .N) P.points X C (liftExpense d) ≤
      (Cross.periodBox p hd ha).amount X / (Cross.periodBox p hd ha).free := by
  let B := box n d A 0 .N
  let B₀ := Cross.periodBox p hd ha
  let E := liftExpense d
  let μ := freeLaw p d A
  have hX : X ⊆ P.points := fun _ ht => u.mem.mpr ((hx _ ht).trans (by have := u.small;omega))
  have hm : 0<m := by rw [u.width];omega
  have hm' := offer_turn p hd ha hm h hX hx'
  rw [Vessel.amount_of B₀ hx',le_div_iff₀ B₀.good,mul_comm]
  apply le_trans _ hm'
  apply mul_le_mul_of_nonneg_left _ B₀.good.le
  have : IsProbabilityMeasure μ := freeLaw_prob p hd A
  obtain ⟨F,hf,hf',hf''⟩ := lifted_jump u h p hd ha hx
  change Integrable F μ at hf
  have ho' : Integrable ((offer B P.points X) ∘ lifted P B) μ := by
    apply (integrable_const (μ:=μ) (rat B P.points X)).mono'
      ((borel_offer _ _ _).comp (lifted_meas P h)).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    obtain ⟨hp,hb⟩ := h.offer_bounds (fun _ => ha) hX (lifted P B x)
    change ‖offer (box n d A 0 .N) P.points X (lifted P B x)‖ ≤ _
    rwa [Real.norm_eq_abs,abs_of_pos hp]
  have he : Integrable (fun x => E-F x) μ := (integrable_const (μ:=μ) E).sub hf
  have he' := (integrable_const (μ:=μ) (1:ℝ)).add (he.div_const 2)
  have ht := integral_mono (he'.const_mul (floorCost B P.points X C E)) ho'
    (fun x => floor_support h (fun _ => ha) hX hC ho hn (lifted P B x) (hf' x) E)
  simp only [Pi.add_apply,integral_const_mul,integral_add
    (integrable_const _) (he.div_const 2),integral_div,integral_sub
    (integrable_const _) hf,integral_const,probReal_univ,one_smul] at ht
  refine le_trans (le_mul_of_one_le_right (floor_pos h X hC E).le
    (show 1 ≤ 1+(E-(∫ x,F x ∂μ))/2 from le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr hf'') (by norm_num)))) ht

end Debye.Slits
