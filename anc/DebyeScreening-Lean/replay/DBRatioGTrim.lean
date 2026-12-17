import DBRatioGround
import DBPinTrim

/-! The dummy coordinates, and all constants from their cosine activities,
drop out of every real density ratio. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

omit [Fintype ι] in
lemma Split.ground (h : Split B I J) (H : Finset ι) : Split (Pins.ground B H) I J :=
  ⟨h.dis,fun e he => h.no e (mem_filter.mp he).1,fun e he => h.rev e (mem_filter.mp he).1⟩

lemma isolates_ground (B : RealBox ι) (H : Finset ι) :
    Isolates (ground B H) univ Hᶜ := by
  refine ⟨subset_univ _,disjoint_sdiff,?_,?_⟩
  · intro e he _ ht
    exact (mem_sdiff.mp ht).2 (mem_compl.mpr (mem_filter.mp he).2.2)
  intro e he _ ht
  exact (mem_sdiff.mp ht).2 (mem_compl.mpr (mem_filter.mp he).2.1)

lemma ground_live (B : RealBox ι) (hi : I ⊆ Hᶜ) (u : I → ℝ) :
    (ground B H).weight (put I u) =
      Real.exp (-(∑ i ∈ H,B.activity i)) * B.weight (put I u) := by
  have he (i : ι) (h : i ∈ H) : put I u i = 0 :=
    put_not _ fun h' => mem_compl.mp (hi h') h
  have hw : wipe H (put I u) = put I u := by
    ext i
    by_cases h : i ∈ H
    · simp [wipe,h,he i h]
    simp [wipe,h]
  rw [weight_ground,hw,sum_eq_zero (f:=fun i => put I u i ^ 2) (fun i h => by rw [he i h];norm_num),sub_zero]

lemma fibre_ground (B : RealBox ι) (hi : I ⊆ Hᶜ) :
    fibre (ground B H) I 0 = Real.exp (-(∑ i ∈ H,B.activity i)) * fibre B I 0 := by
  simp only [fibre,zero_add,ground_live B hi,integral_const_mul]

theorem Vessel.rat_ground (P : Vessel ι) (hh : H.Nonempty) (X : Finset ι) :
    rat (ground P.B H) univ (X \ H) = P.amount (H ∪ X) / P.amount H := by
  have h₀ := ground_grounded P.B H (P.interior H hh)
  have h₁ : X \ H ⊆ Hᶜ := fun _ hh => mem_compl.mpr (mem_sdiff.mp hh).2
  have h₂ : Hᶜ \ (X \ H) = (H ∪ X)ᶜ := by ext; simp; tauto
  rw [(isolates_ground P.B H).rat_eq (admits_all h₀ _) (ground_positive _ _ P.pos) h₁,
    rat,fibre_ground P.B (show Hᶜ \ (X \ H) ⊆ Hᶜ from sdiff_subset),
    fibre_ground P.B (Subset.refl Hᶜ),h₂,P.amount_of (hh.mono subset_union_left),P.amount_of hh]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

end Debye.Pins
