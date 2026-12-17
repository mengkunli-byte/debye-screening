import DBRatioPatchFloor
import DBRatioInvoice
/-! Eliminating normalization constants from a patch invoice. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

variable {a : ι → ℝ} {C L R E : ℝ}

structure Receipt (B : RealBox ι) (I X : Finset ι) (a : ι → ℝ) (C L R E : ℝ) : Prop where
  pos : 0 ≤ a
  c : 0 < C
  l : 0 ≤ L
  r : 0 ≤ R
  old : PhaseWindow a C L (oldZ B I)
  new : PhaseWindow a C L (newZ B I X)
  tip : spike B I X a R
  avg : AvgEnergy B I X E

def fee (C L R E : ℝ) := ((C+C^3)*L+C^2*R)*C^2 / Real.exp (-E/2)

lemma Receipt.fee_nn (h : Receipt B I X a C L R E) : 0 ≤ fee C L R E := by
  have := h.c
  have := h.l
  have := h.r
  unfold fee
  positivity

lemma Receipt.discount (h : Receipt (ground B H) I (X\H) a C L R E)
    (hg : (ground B H).Grounded) (hb : ∀ i,0 ≤ B.activity i) (hx : X ⊆ I) :
    CoordLip (fun i => fee C L R E * a i)
      (charge B H I X (floorCost (ground B H) I (X\H) C E)) := by
  have hh := admits_all hg I
  have hp := floor_pos hh (X\H) h.c E
  have ht := toll_pos hh (X\H)
  have hc := h.c
  intro p x y he
  rw [charge,charge,←sub_div,abs_div,abs_of_pos hp]
  apply (div_le_div_of_nonneg_right
    (offer_slope hh (ground_positive B H hb) (sdiff_subset.trans hx)
      h.pos hc.le h.l h.r h.old h.new h.tip p x y he) hp.le).trans_eq
  unfold floorCost fee
  field_simp

theorem Vessel.receipt (P : Vessel ι) (hh : H.Nonempty) (hx : X⊆I)
    (h : Receipt (ground P.B H) I (X\H) a C L R E) :
    ∃ D : ℝ,0 < D ∧ D ≤ P.amount (H ∪ X) / P.amount H ∧
      CoordLip (fun i => fee C L R E*a i) (charge P.B H I X D) := by
  have hg := ground_grounded P.B H (P.interior H hh)
  refine ⟨_,floor_pos (admits_all hg I) _ h.c E,?_,h.discount hg P.pos hx⟩
  rw [← P.rat_ground hh]
  exact average_floor hg (ground_positive P.B H P.pos) (sdiff_subset.trans hx)
    h.c h.old h.new h.avg

end Debye.Pins
