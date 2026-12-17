import DBRatioFocus
import DBRatioJumpMean
/-! The local change of tilt, including the determinant, is independent
of bonds deleted away from the patch. The averaging law need not be. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox
namespace Focus
variable {C : RealBox ι} (hf : Focus B C I)
include hf

lemma on_put (H : Finset ι) (u : I → ℝ) :
    (ground B H).bare.weight (put I u) = (ground C H).bare.weight (put I u) := by
  rw [bare_weight,bare_weight,hf.q _ _ (fun _ hi => put_not _ hi)]

lemma bare_partition (H : Finset ι) :
    fibre (ground B H).bare I 0 = fibre (ground C H).bare I 0 := by
  simp only [fibre,zero_add,hf.on_put]

lemma cost_eq (H X : Finset ι) : toll (ground B H) I X = toll (ground C H) I X := by
  rw [toll,toll,hf.bare_partition,(hf.mono sdiff_subset).bare_partition]
  simp only [ground,hf.act]

lemma waves (H : Finset ι) (x : ι → ℝ) :
    waveFactor (ground B H) I x = waveFactor (ground C H) I x := by
  rw [waveFactor,waveFactor,probe,probe,hf.bare_partition]
  simp only [hf.on_put]
  simp only [inner,ground,hf.act]

lemma energy (h : Admits (ground B H) I) (X : Finset ι) (x : ι → ℝ) :
    (ground B H).q (jump (ground B H) I X x) =
    (ground C H).q (jump (ground C H) I X x) := by
  rw [hf.q _ _ (jump_out _ _ _ _),jump,jump,hf.ext h,
    (hf.mono sdiff_subset).ext (h.mono sdiff_subset)]

lemma old (h : Admits (ground B H) I) :
    oldZ (ground B H) I = oldZ (ground C H) I := by
  ext x
  rw [oldZ,oldZ,hf.ext h,hf.waves]

lemma new (h : Admits (ground B H) I) (X : Finset ι) :
    newZ (ground B H) I X = newZ (ground C H) I X := by
  ext x
  rw [newZ,newZ,(hf.mono sdiff_subset).ext (h.mono sdiff_subset),
    (hf.mono sdiff_subset).waves]

lemma tip {a : ι → ℝ} {R : ℝ} (h : Admits (ground B H) I)
    (hs : spike (ground C H) I X a R) :
    spike (ground B H) I X a R := by
  intro p
  rw [hf.energy h]
  exact hs p

end Focus
end Debye.Pins
