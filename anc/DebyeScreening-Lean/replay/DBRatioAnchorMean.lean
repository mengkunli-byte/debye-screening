import DBRatioLedger
import DBFoldRisk
import DBWindGrid

/-! The ungrounded first step. Harmonic square averages, with an arbitrary
real centering constant, are controlled by the local Dirichlet energy. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins RealBox Shell
open scoped Classical
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}

variable {p : Site n} {I : Finset (Site n)}

lemma square_mean_aux (a b c d x m : ℝ) (h : 4*x=a+b+c+d) :
    4*(x-m)^2 ≤ (a-m)^2+(b-m)^2+(c-m)^2+(d-m)^2 := by
  linarith only [sq_nonneg (a-x),sq_nonneg (b-x),sq_nonneg (c-x),sq_nonneg (d-x),
    congrArg (fun t => 2*(x-m)*t) h]

lemma ext_harmonic (h : Admits (box n d A 0 .N) I) (x : Heights n)
    (i : Site n) (hi : i∈I) (he : groundedEnds i=0) :
    4*extension (box n d A 0 .N) I x i =
      four (zeroExt (extension (box n d A 0 .N) I x)) (node i) := by
  have hp := ext_test h x (Pi.single i 1) (fun j hj => by
    have hji : j ≠ i := fun he => hj (he.symm ▸ hi)
    simp [hji])
  rw [polar_lap_inside _ _ he,zero_mul,add_zero] at hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left h.1.ne')

lemma harmonic_square (h : Admits (box n d A 0 .N) I) (x : Heights n)
    (p : Site n) (N : ℕ) (k : ℝ)
    (he : ∀ i∈I,groundedEnds i = 0)
    (hi : ∀ u ∈ Icc (-(N:ℤ)) N,∀ v ∈ Icc (-(N:ℤ)) N,
      ∃ i∈I,node i=((node p).1+u,(node p).2+v)) :
    (N:ℝ)^2 * (extension (box n d A 0 .N) I x p-k)^2 ≤
      512 * (∑ i∈I,(extension (box n d A 0 .N) I x i-k)^2) := by
  let f := extension (box n d A 0 .N) I x
  let g := fun u v => (zeroExt f ((node p).1+u,(node p).2+v)-k)^2
  have hm := submean g N (fun _ _ _ _ => sq_nonneg _) (by
    intro u hu v hv
    obtain ⟨i,hI,hn⟩ := hi u (Ioo_subset_Icc_self hu) v (Ioo_subset_Icc_self hv)
    have ht : 4*f i = four (zeroExt f) (node i) := ext_harmonic h x i hI (he i hI)
    rw [←zeroExt_node f i,hn] at ht
    simp only [four] at ht
    simp only [g,←add_assoc,←add_sub_assoc]
    apply square_mean_aux
    linarith only [ht])
  rw [show g 0 0 = (f p-k)^2 by simp [g],←sum_product'] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have : Nonempty (Site n) := ⟨p⟩
  let j := fun a : Point => Function.invFun (@node n) (node p + a)
  have hj (a : Point) (ha : a ∈ Icc (-(N:ℤ)) N ×ˢ Icc (-(N:ℤ)) N) :
      j a ∈ I ∧ node (j a) = node p + a := by
    obtain ⟨i,hi,hn⟩ := hi _ (mem_product.mp ha).1 _ (mem_product.mp ha).2
    change node i = node p + a at hn
    have hj' : j a = i := by unfold j; rw [←hn,Function.leftInverse_invFun node_inj _]
    rwa [hj',and_iff_right hi]
  apply sum_le_sum_of_injOn j
  · intro a ha b hb hab
    exact add_left_cancel (a:=node p) ((hj a ha).2.symm.trans
      ((congrArg node hab).trans (hj b hb).2))
  · intro a ha
    obtain ⟨a,hb,rfl⟩ := mem_image.mp ha
    exact (hj a hb).1
  · intro a ha
    change (zeroExt f (node p+a)-k)^2 ≤ (f (j a)-k)^2
    rw [←(hj a ha).2,zeroExt_node]
  · exact fun _ _ _ => sq_nonneg _

def centerH (P : SquareBlock n m) (B : RealBox (Site n)) (x : Heights n) :=
  fullMean (P.projection (extension B P.points x))

def oscillation (P : SquareBlock n m) (B : RealBox (Site n)) (i : Site n) (x : Heights n) :=
  extension B P.points x i - centerH P B x

lemma oscillation_grad (u : RingBox P c R N) (h : Admits (box n d A 0 .N) P.points)
    (hi : rangeOf c i ≤ 2*N) (x : Heights n) :
    oscillation P (box n d A 0 .N) i x ^ 2 ≤ 165888 * grad x := by
  let B := box n d A 0 .N
  let f := extension B P.points x
  have hm := harmonic_square h x i N (centerH P B x) u.inner (u.enclosed hi)
  rw [SquareBlock.points,sum_map] at hm
  have hs : 0 < m := by rw [u.width];omega
  have hh : (∑ j,(f (P.put j) - centerH P B x)^2) ≤ 4*(m:ℝ)^2*grad f :=
    (cell_poincare hs (P.projection f)).trans
      (mul_le_mul_of_nonneg_left (P.grad_le f) (by positivity))
  have he := ext_min h x x (fun _ _ => rfl)
  have hk : 0 < stiffness d := h.1
  have hq (v : Heights n) : B.q v = stiffness d * grad v := by
    change (box n d A 0 .N).q v = _
    simp [RealBox.q,box,grad,diffCost,mul_sum]
  have hf : grad f ≤ grad x := by
    apply le_of_mul_le_mul_left _ hk
    rw [←hq,←hq]
    exact he
  have hn := u.pos
  have hu : (m:ℝ) ≤ 9*N := by exact_mod_cast u.diameter
  have hw := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2) hf
    (grad_nonneg _) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)^2 by positivity)
  change (N:ℝ)^2 * (f i-centerH P B x)^2 ≤ _
  change (N:ℝ)^2 * (f i-centerH P B x)^2 ≤ 512*(∑ j,(f (P.put j)-centerH P B x)^2) at hm
  linarith only [hm,hh,hw]

end Debye.Slits
