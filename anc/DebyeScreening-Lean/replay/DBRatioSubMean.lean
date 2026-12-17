import DBRatioSub
import DBSubMean
/-! Uniform local averaging for the harmonic boundary coefficients
in boxes with arbitrary old slits. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox Grid Grid.Poisson

variable {n : ℕ} {d A t : ℝ} {b : Wall} {H I : Finset (Site n)}


lemma ext_avg (h : Admits (ground (box n d A t b) H) I) (ht : 0 ≤ t)
    (u : Heights n) (hu : 0 ≤ u) (p : Site n) (N : ℕ)
    (he : ∀ i∈I,groundedEnds i = 0)
    (hi : ∀ x ∈ Icc (-(N:ℤ)) N,∀ y ∈ Icc (-(N:ℤ)) N,
      ∃ i∈I,node i=((node p).1+x,(node p).2+y)) :
    (N:ℝ)^2 * extension (ground (box n d A t b) H) I u p ≤
      512 * (∑ i∈I,extension (ground (box n d A t b) H) I u i) := by
  let f := extension (ground (box n d A t b) H) I u
  have hf : 0 ≤ f := ext_nonneg h u hu
  let g := fun x y => zeroExt f ((node p).1+x,(node p).2+y)
  have hm := submean g N (fun _ _ _ _ => zeroExt_pos hf _) (by
    intro x hx y hy
    obtain ⟨i,hI,hn⟩ := hi x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)
    have ht' : 4*f i ≤ four (zeroExt f) (node i) := ext_sub h ht u hu i hI (he i hI)
    rw [←zeroExt_node f i,hn] at ht'
    simp only [four] at ht'
    simp only [g,←add_assoc,←add_sub_assoc]
    linarith only [ht'])
  rw [show g 0 0 = f p by simp [g],←sum_product'] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have : Nonempty (Site n) := ⟨p⟩
  let j := fun a : Point => Function.invFun (@node n) (node p + a)
  have hj (a : Point) (ha : a ∈ Icc (-(N:ℤ)) N ×ˢ Icc (-(N:ℤ)) N) :
      j a ∈ I ∧ node (j a) = node p + a := by
    obtain ⟨i,hi,hn⟩ := hi _ (mem_product.mp ha).1 _ (mem_product.mp ha).2
    change node i = node p + a at hn
    have hj' : j a = i := by
      unfold j
      rw [←hn,Function.leftInverse_invFun node_inj _]
    rwa [hj',and_iff_right hi]
  apply sum_le_sum_of_injOn j
  · intro a ha b hb hab
    exact add_left_cancel (a:=node p) ((hj a ha).2.symm.trans
      ((congrArg node hab).trans (hj b hb).2))
  · intro a ha
    obtain ⟨a,hb,rfl⟩ := mem_image.mp ha
    exact (hj a hb).1
  · intro a ha
    change zeroExt f (node p+a) ≤ f (j a)
    rw [←(hj a ha).2,zeroExt_node]
  · exact fun i _ _ => hf i

end Debye.Pins
