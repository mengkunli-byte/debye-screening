import DBRatioAnchorMean

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins RealBox Shell
open scoped Classical
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}

variable {p : Site n} {I : Finset (Site n)}


def meanRead (P : SquareBlock n m) : LinearReading (Site n) where
  toFun x := fullMean (P.projection x)
  map_add' x y := by simp [fullMean,SquareBlock.projection,sum_add_distrib,add_div]
  map_smul' a x := by simp [fullMean,SquareBlock.projection,←mul_sum,mul_div_assoc]

lemma osc_read (P : SquareBlock n m) (h : Admits B P.points) (i : Site n) :
    ∃ v, oscillation P B i = fieldSum v := by
  obtain ⟨L,hL⟩ := ext_linear h
  let f := (LinearMap.proj i - meanRead P).comp L
  refine ⟨LinearReading.volt f,?_⟩
  rw [←LinearReading.repr f]
  ext x
  simp only [f,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.proj_apply,hL]
  rfl

lemma oscillation_risk (u : RingBox P c R N) (h : Admits (box n d A 0 .N) P.points)
    (p : Site n) (hd : 0 < d) (ha : 0 ≤ A) (hi : rangeOf c i ≤ 2*N) :
    Integrable (fun x => oscillation P (box n d A 0 .N) i x ^ 2) (freeLaw p d A) ∧
    (∫ x,oscillation P (box n d A 0 .N) i x ^ 2 ∂freeLaw p d A) ≤
      165888 / stiffness d := by
  obtain ⟨v,hv⟩ := osc_read P h i
  have hu : ∑ i, v i = 0 := by
    have hp := oscillation_grad u h hi (fun _ => 1)
    simp only [hv,fieldSum,mul_one,grad,diffCost,sub_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,sum_const_zero,mul_zero] at hp
    exact sq_eq_zero_iff.mp (le_antisymm hp (sq_nonneg _))
  rw [hv]
  constructor
  · simpa only [fieldSum,mul_comm] using freeLaw_integrable p hd A v hu
  apply (true_bare p hd ha v hu).trans
  have hk : 0 < stiffness d := h.1
  refine dual_from_primal (anchored p d hd) _ _ (by positivity) ?_
  intro x
  rw [source_apply,anchor_base]
  have hg := oscillation_grad u h hi x
  rw [hv,fieldSum] at hg
  refine hg.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
  field_simp
  exact le_refl _

lemma ext_translate (h : Admits (box n d A 0 .N) I) (x : Heights n) (a : ℝ) :
    extension (box n d A 0 .N) I (fun i => x i+a) =
      fun i => extension (box n d A 0 .N) I x i+a := by
  have hc : extension (box n d A 0 .N) I (fun _ => a) = fun _ => a := by
    apply ext_exact h
    intro y _
    simp [RealBox.polar,box]
  obtain ⟨L,hL⟩ := ext_linear h
  rw [show (fun i => x i + a) = x + (fun _ => a) from rfl,
    ←hL,map_add,hL,hL,hc]
  rfl

lemma centerH_translate (hm : 0<m) (h : Admits (box n d A 0 .N) P.points)
    (x : Heights n) (a : ℝ) :
    centerH P (box n d A 0 .N) (fun i => x i+a) = centerH P (box n d A 0 .N) x+a := by
  simp only [centerH,ext_translate h,fullMean,SquareBlock.projection,sum_add_distrib,
    sum_const,card_univ,site_card,nsmul_eq_mul,Nat.cast_pow,add_div]
  field_simp

lemma centerH_meas (P : SquareBlock n m) (h : Admits B P.points) :
    Measurable (centerH P B) := by
  obtain ⟨L,hL⟩ := ext_linear h
  have he : centerH P B = (meanRead P).comp L := by
    ext x
    rw [LinearMap.comp_apply,hL]
    rfl
  rw [he]
  exact LinearMap.continuous_of_finiteDimensional _ |>.measurable

end Debye.Slits
