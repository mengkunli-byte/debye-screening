import DBSubPrice
import DBRatioFocus

open Finset MeasureTheory
noncomputable section
namespace Debye.Pins
open Grid Grid.Poisson
variable {n : ℕ} {I H : Finset (Site n)} {d A t : ℝ} {b : Wall} {a W : ℝ}
  {B : RealBox (Site n)}

theorem ext_point' (hf : Focus B (box n d A t b) I) (h : Admits B Hᶜ)(ht : 0 ≤ t) (ha : 0 ≤ A)
    (p : Site n) {N : ℕ} (hn : 0 < N)
    (he : ∀ i ∈ I,groundedEnds i = 0) (hw : ∀ i ∈ I, |(i.1.val:ℝ) - a| ≤ W)
    (hi : ∀ x ∈ Icc (-(N:ℤ)) N,∀ y ∈ Icc (-(N:ℤ)) N,
      ∃ i∈I,node i=((node p).1+x,(node p).2+y))
    {V : ℝ} (hv : (∫ x,(∑ i ∈ I,x i)^2 ∂(ground B H).law) ≤ V) :
    (∫ x,(extension (ground B H) I x p)^2 ∂(ground B H).law) ≤
      524288*(V+stripPrice d W I.card)/(N:ℝ)^4 := by
  have hg := ground_grounded _ _ h
  have hp : ∀ i,0≤B.activity i := by rw [hf.act]; exact fun _ => ha
  have hk : 0 < stiffness d := h.1.trans_eq hf.coeff
  have hu := admits_all hg I
  apply point_extension hg (ground_positive _ _ hp) hv _ hn
  · intro x hx
    rw [hf.ext hu x]
    exact ext_avg (hf.admit hu) ht x hx p N he hi
  intro v hv
  rw [hf.q H v hv]
  exact strip_bound hk ht H he hw v hv

end Debye.Pins
