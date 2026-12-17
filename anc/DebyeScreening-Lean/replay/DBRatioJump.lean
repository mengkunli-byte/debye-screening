import DBRatioPinFactor
/-! The exact local density cost separates into a configuration-independent
constant, a bare Gaussian jump cost, and a quotient of two wave factors. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

lemma ext_eq (h : Admits B I) {x y : ι → ℝ} (he : ∀ i∉I,x i=y i) :
    extension B I x = extension B I y := by
  obtain ⟨L,hL⟩ := ext_linear h
  rw [←hL,←hL,←sub_eq_zero,←map_sub,hL]
  have hs (i) (hi : i∉I) : extension B I (x-y) i = 0 := by
    rw [ext_out _ _ _ i hi,Pi.sub_apply,he _ hi,sub_self]
  obtain ⟨u,hu⟩ := as_put hs
  have hz : u=0 := by
    by_contra hn
    have hh := h.dual_pos u hn
    rw [←polar_diag] at hh
    rw [hu,ext_test h (x-y) _ hs] at hh
    exact hh.false
  rwa [hz,map_zero,eq_comm] at hu

def jump (B : RealBox ι) (I X : Finset ι) (x : ι → ℝ) :=
  extension B (I\X) (wipe I x) - extension B I x

def toll (B : RealBox ι) (I X : Finset ι) :=
  Real.exp (∑ i∈X,B.activity i) * (fibre B.bare (I\X) 0 / fibre B.bare I 0)

lemma toll_pos (h : Admits B I) (X : Finset ι) : 0 < toll B I X :=
  mul_pos (Real.exp_pos _) (div_pos (wave_bare_pos (h.mono sdiff_subset)) (wave_bare_pos h))

lemma jump_out (B : RealBox ι) (I X : Finset ι) (x : ι → ℝ)
    (i : ι) (hi : i∉I) : jump B I X x i = 0 := by
  have hn : i ∉ I\X := fun he => hi (sdiff_subset he)
  simp [jump,ext_out _ _ _ i hi,ext_out _ _ _ i hn,wipe,hi]

lemma jump_pyth (h : Admits B I) (X : Finset ι) (x : ι → ℝ) :
    B.q (extension B (I\X) (wipe I x)) =
      B.q (extension B I x) + B.q (jump B I X x) := by
  have he := B.q_add (extension B I x) (jump B I X x)
  rw [ext_test h x _ (jump_out B I X x),mul_zero,add_zero,
    show extension B I x + jump B I X x = extension B (I\X) (wipe I x)
      by unfold jump;abel] at he
  exact he

lemma offer_exact (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i) (hx : X ⊆ I)
    (x : ι → ℝ) :
    offer B I X x = toll B I X * Real.exp (-B.q (jump B I X x)/2) *
      (waveFactor B (I\X) (extension B (I\X) (wipe I x)) /
        waveFactor B I (extension B I x)) := by
  have hh := h.mono (show I\X ⊆ I from sdiff_subset)
  have he : extension B I (wipe I x) = extension B I x :=
    ext_eq h (fun i hi => ite_eq_right hi)
  have hs : inner B (I\X)ᶜ (wipe I x) = inner B Iᶜ (wipe I x) + ∑ i∈X,B.activity i := by
    have hu : (I\X)ᶜ = Iᶜ ∪ X := by ext i;simp;tauto
    have hd : Disjoint Iᶜ X := disjoint_left.mpr (fun _ hi hx' => mem_compl.mp hi (hx hx'))
    rw [inner,hu,sum_union hd,inner]
    congr 1
    exact sum_congr rfl fun i hi => by simp [wipe,hx hi]
  have hf : Real.exp (inner B (I\X)ᶜ (wipe I x) - B.q (extension B (I\X) (wipe I x))/2) =
      Real.exp (inner B Iᶜ (wipe I x) - B.q (extension B I x)/2) *
        Real.exp (∑ i∈X,B.activity i) * Real.exp (-B.q (jump B I X x)/2) := by
    rw [hs,jump_pyth h,←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  rw [offer,fibre_factor hh,fibre_factor h,he,hf,toll]
  have hw := wave_ext_pos h ha x
  have hp := wave_bare_pos h
  field_simp

end Debye.Pins
