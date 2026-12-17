import DBRatioLift

/-! The pin determinant, its one-point marginal and its joint law on
disjoint patches. No approximation and no assumptions on the sizes
of either likelihood are used here. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

lemma Admits.insert_one (h : Admits B S) (ha : ∀ i,0 ≤ B.activity i)
    (hx : X ⊆ I) (hi : I ⊆ S) :
    (∫ w,B.weight (put S w) * offer B I X (put S w)) = fibre B (S \ X) 0 := by
  simpa only [fibre,zero_add,mul_one] using h.insert_weight ha hx hi
    (F:=fun _ => 1) measurable_const
    (C:=1) (fun _ => by simp) (fun _ _ => rfl)

theorem offer_mean (hg : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (hx : X ⊆ I) : (∫ x,offer B I X x ∂B.law) = rat B univ X := by
  rw [← probe_all,Pins.probe,(admits_all hg univ).insert_one ha hx (subset_univ I),rat]

theorem Split.offer_joint (h : Split B I J)
    (hg : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (hx : X ⊆ I) (hy : Y ⊆ J) :
    (∫ x,offer B I X x * offer B J Y x ∂B.law) = rat B univ (X ∪ Y) := by
  have hw := (admits_all hg J).offer_bounds ha hy
  have hj : J ⊆ univ \ X := fun i hi =>
    mem_sdiff.mpr ⟨mem_univ i,fun hh => disjoint_right.mp h.dis hi (hx hh)⟩
  have hm : ∀ x,|offer B J Y x| ≤ rat B J Y := fun x => by
    rw [abs_of_pos (hw x).1];exact (hw x).2
  rw [← probe_all,Pins.probe,(admits_all hg univ).insert_weight ha hx
      (subset_univ I) (borel_offer _ _ _) hm (h.invariant Y),
      (admits_all hg (univ \ X)).insert_one ha hy hj,rat,
      show (univ \ X) \ Y = univ \ (X ∪ Y) by ext; simp]

def charge (B : RealBox ι) (H I X : Finset ι) (D : ℝ) (x : ι → ℝ) :=
  offer (ground B H) I (X \ H) x / D

lemma Vessel.charge_one (P : Vessel ι) (hh : H.Nonempty)
    (hx : X ⊆ I) {D : ℝ} (hd : 0 < D) :
    P.amount (H ∪ X) = P.amount H *
      onePin (ground P.B H).law D (charge P.B H I X D) := by
  have hg := ground_grounded P.B H (P.interior H hh)
  simp only [onePin,charge,mul_div_cancel₀ _ hd.ne']
  rw [offer_mean hg (ground_positive _ _ P.pos) (sdiff_subset.trans hx),
    P.rat_ground hh,mul_div_cancel₀ _ (P.amount_pos _).ne']

theorem Vessel.effective (P : Vessel ι) (hh : H.Nonempty)
    (hx : X ⊆ I) (hy : Y ⊆ J) (h : Split P.B I J) {D E : ℝ}
    (hd : 0 < D) (he : 0 < E) :
    Effective P H X Y (ground P.B H) D E (charge P.B H I X D) (charge P.B H J Y E) := by
  refine ⟨P.charge_one hh hx hd,P.charge_one hh hy he,?_⟩
  have hg := ground_grounded P.B H (P.interior H hh)
  simp only [mixedPin,charge,mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ he.ne']
  rw [(h.ground H).offer_joint hg (ground_positive _ _ P.pos)
    (sdiff_subset.trans hx) (sdiff_subset.trans hy),
    show X \ H ∪ (Y \ H) = (X ∪ Y) \ H by ext; simp; tauto,
    P.rat_ground hh,mul_div_cancel₀ _ (P.amount_pos _).ne',union_assoc]

end Debye.Pins
