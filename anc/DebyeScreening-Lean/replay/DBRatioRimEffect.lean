import DBRatioJumpBound
import DBRatioSubPoint
/-! A harmonic correction does not see any exterior site past the first rim. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox Grid Grid.Poisson

variable {n : ℕ} {d A t : ℝ} {b : Wall} {H I : Finset (Site n)}


lemma ext_exact {ι : Type} [DecidableEq ι] [Fintype ι]
    {B : RealBox ι} {P : Finset ι} (h : Admits B P) (u : ι → ℝ)
    (ho : ∀ v : ι → ℝ, (∀ i∉P,v i=0) → B.polar u v = 0) :
    extension B P u = u := by
  let c := correction B P u
  have hc := ext_orth h u c
  have hp := ho (put P c) (fun _ hi => put_not _ hi)
  change B.polar (u-put P c) (put P c) = 0 at hc
  rw [←action_apply,map_sub,LinearMap.sub_apply,action_apply,
    action_apply,polar_diag,hp,zero_sub,neg_eq_zero] at hc
  have he : c=0 := by
    by_contra hh
    exact (h.dual_pos c hh).ne' hc
  change u - put P c = u
  rw [he,map_zero,sub_zero]

def OnRim (I : Finset (Site n)) (p : Site n) : Prop :=
  p ∉ I ∧ ∃ i∈I, step p i ∨ step i p

lemma ext_remote {p : Site n} (h : Admits (ground (box n d A t b) H) I)
    (hp : p ∉ I) (hn : ¬ OnRim I p) :
    extension (ground (box n d A t b) H) I (Pi.single p 1) = Pi.single p 1 := by
  apply ext_exact h
  intro v hv
  unfold polar
  rw [←zero_add (0:ℝ)]
  apply congrArg₂
  · apply sum_eq_zero
    intro i _
    by_cases hi : i=p
    · simp [hi,hv _ hp]
    simp [hi]
  · apply sum_eq_zero
    intro e he
    have hs : step e.1 e.2 := (mem_bonds _).mp (mem_filter.mp he).1
    by_cases hu : e.1=p
    · have h2 : e.2∉I := fun h2 => hn ⟨hp,e.2,h2,Or.inl (hu ▸ hs)⟩
      simp [hu,hv _ hp,hv _ h2]
    by_cases hw : e.2=p
    · have h1 : e.1∉I := fun h1 => hn ⟨hp,e.1,h1,Or.inr (hw ▸ hs)⟩
      simp [hw,hv _ hp,hv _ h1]
    simp [hu,hw]

lemma ext_unseen {p : Site n} {J : Finset (Site n)}
    (h : Admits (ground (box n d A t b) H) J) (hj : J⊆I)
    (hp : p ∉ I) (hn : ¬ OnRim I p) :
    extension (ground (box n d A t b) H) J (Pi.single p 1) = Pi.single p 1 := by
  apply ext_remote h (fun h => hp (hj h))
  rintro ⟨_,i,hi,hi'⟩
  exact hn ⟨hp,i,hj hi,hi'⟩

lemma jump_remote {p : Site n} (h : Admits (ground (box n d A t b) H) I)
    (hn : ¬ OnRim I p) (X : Finset (Site n)) :
    jump (ground (box n d A t b) H) I X (Pi.single p 1) = 0 := by
  by_cases hp : p∈I
  · exact jump_frozen h _ hp
  have hw : wipe I (Pi.single p 1) = Pi.single p 1 := by
    apply wipe_zero
    intro i hi
    have he : i ≠ p := fun he => hp (he ▸ hi)
    simp [he]
  rw [jump,hw,ext_remote h hp hn,
    ext_unseen (h.mono sdiff_subset) sdiff_subset hp hn,sub_self]

end Debye.Pins
