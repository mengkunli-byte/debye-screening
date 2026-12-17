import DBRatioJump
/-! The price of inserting X is at most the energy of a cutoff
times the pre-insertion harmonic extension. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

lemma jump_cutoff (h : Admits B I) (x η : ι → ℝ)
    (hi : ∀ i∉I,η i=0) (hx : ∀ i∈X,η i=1) :
    B.q (jump B I X x) ≤ B.K *
      (∑ e ∈ B.bonds,(η e.1 - η e.2)^2 *
        extension B I x e.1 * extension B I x e.2) := by
  let f := extension B I x
  have hm (i) (h1 : i∉I\X) : wipe I x i = (f + -(η*f)) i := by
    by_cases h2 : i∈I
    · have h3 : i∈X := by by_contra hn; exact h1 (mem_sdiff.mpr ⟨h2,hn⟩)
      simp [wipe,h2,hx i h3]
    simp [wipe,h2,hi i h2,f,ext_out _ _ _ i h2]
  have hs := ext_min (h.mono sdiff_subset) _ _ hm
  have hn : B.q (-(η*f)) = B.q (η*f) := by simpa using B.q_smul (-1) (η*f)
  have ho : B.polar f (-(η*f)) = 0 :=
    ext_test h x _ (fun i hh => by simp [hi i hh])
  have hp : B.polar f (η^2*f) = 0 :=
    ext_test h x _ (fun i hh => by simp [hi i hh])
  rw [jump_pyth h,B.q_add,ho,hn,B.caccioppoli,hp,mul_zero,add_zero,zero_add] at hs
  exact le_of_add_le_add_left hs

lemma jump_sub (h : Admits B I) (X : Finset ι) (x y : ι → ℝ) :
    jump B I X (x-y) = jump B I X x - jump B I X y := by
  obtain ⟨L,hL⟩ := ext_linear h
  obtain ⟨M,hM⟩ := ext_linear (h.mono (show I\X ⊆ I from sdiff_subset))
  have hw : wipe I (x-y) = wipe I x - wipe I y := by
    ext i;by_cases hi : i∈I <;> simp [wipe,hi]
  simp only [jump,hw,←hM,←hL,map_sub]
  abel

lemma jump_smul (h : Admits B I) (X : Finset ι) (c : ℝ) (x : ι → ℝ) :
    jump B I X (c • x) = c • jump B I X x := by
  obtain ⟨L,hL⟩ := ext_linear h
  obtain ⟨M,hM⟩ := ext_linear (h.mono (show I\X ⊆ I from sdiff_subset))
  have hw : wipe I (c • x) = c • wipe I x := by
    ext i;by_cases hi : i∈I <;> simp [wipe,hi]
  simp only [jump,hw,←hM,←hL,map_smul,smul_sub]

lemma jump_delta (h : Admits B I) (X : Finset ι) (p : ι) (x y : ι → ℝ)
    (he : ∀ i, i≠p → x i=y i) :
    B.q (jump B I X x-jump B I X y) =
      (x p-y p)^2 * B.q (jump B I X (Pi.single p 1)) := by
  have hu : x-y=(x p-y p) • Pi.single p 1 := by
    ext i;by_cases hi : i=p
    · simp [hi]
    simp [he i hi,hi]
  rw [← jump_sub h,hu,jump_smul h,B.q_smul]

lemma jump_frozen (h : Admits B I) (X : Finset ι) {p : ι} (hp : p∈I) :
    jump B I X (Pi.single p 1) = 0 := by
  obtain ⟨L,hL⟩ := ext_linear h
  obtain ⟨M,hM⟩ := ext_linear (h.mono (show I\X ⊆ I from sdiff_subset))
  have he (i) (hi : i∉I) : (Pi.single p 1 : ι→ℝ) i = (0:ι→ℝ) i := by
    exact Pi.single_eq_of_ne (show i ≠ p from fun h => hi (h.symm ▸ hp)) _
  have hw : wipe I (Pi.single p 1) = 0 := by
    ext i;by_cases hi : i∈I
    · simp [wipe,hi]
    simp [wipe,hi,he i hi]
  rw [jump,hw,ext_eq h he,←hL,←hM,map_zero,map_zero,sub_self]

end Debye.Pins
