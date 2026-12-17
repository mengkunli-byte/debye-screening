import DBPinTensor

/-!
# Trimming a pin density to a full component
All statements except the final specialization allow zero mass on every
site. Previously pinned sites are parameters, not extra random variables.
-/
open Finset MeasureTheory
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T U : Finset ι} {B : RealBox ι}
  {F G : (ι → ℝ) → ℝ}

structure Isolates (B : RealBox ι) (S I : Finset ι) : Prop where
  sub : I ⊆ S
  split : Split B I (S \ I)

omit [Fintype ι] in
lemma Isolates.trim (h : Isolates B S I) (hi : I ⊆ J) (hj : J ⊆ S) :
    Isolates B J I :=
  ⟨hi,h.split.mono (Subset.refl _) (sdiff_subset_sdiff hj (Subset.refl _))⟩

lemma Admits.rat_pos (h : Admits B S) (ha : ∀ i,0 ≤ B.activity i) (I : Finset ι) :
    0 < rat B S I :=
  div_pos ((h.mono sdiff_subset).pos ha 0) (h.pos ha 0)

lemma Admits.one_probe (h : Admits B S) (ha : ∀ i,0 ≤ B.activity i) :
    probe B S 1 = 1 := by
  simpa only [probe,fibre,zero_add,Pi.one_apply,mul_one] using div_self (h.pos ha 0).ne'

lemma Admits.rat_chain (h : Admits B S) (ha : ∀ i,0 ≤ B.activity i) (I J : Finset ι) :
    rat B S (I ∪ J) = rat B S I * rat B (S \ I) J := by
  have hp := ((h.mono (show S \ I ⊆ S from sdiff_subset)).pos ha 0).ne'
  unfold rat
  rw [show S \ (I ∪ J) = (S \ I) \ J by ext; simp; tauto]
  field_simp

theorem Admits.rat_mono (h : Admits B S) (ha : ∀ i,0 ≤ B.activity i)
    (hi : I ⊆ J) (hj : J ⊆ S) : rat B S I ≤ rat B J I := by
  let A := J \ I
  let C := S \ J
  have h₁ : A ∪ I = J := sdiff_union_of_subset hi
  have h₂ : A ∪ C = S \ I := by
    ext i
    have hu : i ∈ I → i ∈ J := fun hx => hi hx
    have hv : i ∈ J → i ∈ S := fun hx => hj hx
    simp only [A,C,mem_union,mem_sdiff]
    tauto
  have h₃ : A ∪ I ∪ C = S := by rw [h₁,union_comm]; exact sdiff_union_of_subset hj
  have h₄ : Disjoint A I := sdiff_disjoint
  have h₅ : Disjoint (A ∪ I) C := h₁ ▸ disjoint_sdiff
  have ht : Admits B (A ∪ I ∪ C) := h₃ ▸ h
  have hw := ht.pair_order ha h₄ h₅
  rw [h₃,h₂,h₁,mul_comm (fibre B S 0)] at hw
  exact (div_le_div_iff₀ (h.pos ha 0) ((h.mono hj).pos ha 0)).mpr hw

theorem Isolates.rat_eq (h : Isolates B S I) (hs : Admits B S)
    (ha : ∀ i,0 ≤ B.activity i) (ht : T ⊆ I) :
    rat B S T = rat B I T := by
  have h₁ : I ∪ (S \ I) = S := by rw [union_comm]; exact sdiff_union_of_subset h.sub
  have h₂ : (I \ T) ∪ (S \ I) = S \ T := by
    ext i
    have hu : i ∈ T → i ∈ I := fun hx => ht hx
    have hv : i ∈ I → i ∈ S := fun hx => h.sub hx
    simp only [mem_union,mem_sdiff]
    tauto
  have u := h.split.fibre (by rw [h₁];exact hs) ha
  have v := (h.split.mono (show I \ T ⊆ I from sdiff_subset) (Subset.refl _)).fibre
    (h₂ ▸ hs.mono (show S \ T ⊆ S from sdiff_subset)) ha
  rw [h₁] at u
  rw [h₂] at v
  unfold rat
  rw [← mul_div_mul_right _ _ (B.weight_pos 0).ne',v,u]
  exact mul_div_mul_right _ _ ((hs.mono sdiff_subset).pos ha _).ne'

theorem Isolates.probe_eq (h : Isolates B S I) (hs : Admits B S)
    (ha : ∀ i,0 ≤ B.activity i) (hf : TestOn F I) :
    probe B S F = probe B I F := by
  have h₁ : I ∪ (S \ I) = S := by rw [union_comm]; exact sdiff_union_of_subset h.sub
  have u := h.split.probe (by rw [h₁];exact hs) ha hf (test_one _)
  rwa [h₁,mul_one,(hs.mono sdiff_subset).one_probe ha,mul_one] at u

end Debye.Pins
