import DBRatioSub
import DBSubChi

/-! A compactly supported horizontal flow for the patch average.
The loss depends on patch width, never on the outer box. -/
open Finset MeasureTheory
noncomputable section
namespace Debye.Pins
open Grid

namespace StripFlow
variable {n : ℕ} {I : Finset (Site n)} (he : ∀ i ∈ I,groundedEnds i = 0)

lemma limits (i : I) (he : ∀ j ∈ I,groundedEnds j = 0) :
    0 < i.val.1.val ∧ i.val.1.val+1 < n := by
  have h := he _ i.property
  unfold groundedEnds at h
  split_ifs at h <;> omega

include he in
def pos (i : I) : Site n × Site n :=
  (i.val,(⟨i.val.1.val+1,(limits i he).2⟩,i.val.2))

def neg (i : I) : Site n × Site n :=
  ((⟨i.val.1.val-1,by omega⟩,i.val.2),i.val)

lemma pos_inj : Function.Injective (pos he) :=
  fun _ _ h => Subtype.ext (congrArg Prod.fst h)

lemma neg_inj (I : Finset (Site n)) : Function.Injective (neg (I:=I)) :=
  fun _ _ h => Subtype.ext (congrArg Prod.snd h)

def path := (univ.image (pos he)) ∪ (univ.image (neg (I:=I)))

lemma path_size : (path he).card ≤ 2*I.card := by
  apply (card_union_le _ _).trans
  rw [card_image_of_injective _ (pos_inj he),card_image_of_injective _ (neg_inj I),
    card_univ,Fintype.card_coe,two_mul]

lemma path_step {e : Site n × Site n} (h : e ∈ path he) :
    e.1.1.val+1=e.2.1.val ∧ e.1.2=e.2.2 := by
  rcases mem_union.mp h with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨rfl,rfl⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨Nat.sub_add_cancel (limits i he).1,rfl⟩

lemma path_sub : path he ⊆ bonds n := by
  intro e h
  obtain ⟨h₁,h₂⟩ := path_step he h
  exact (mem_bonds _).mpr (Or.inl ⟨h₁,congrArg Fin.val h₂⟩)

def flow (a : ℝ) (e : Site n × Site n) :=
  2*((e.1.1.val:ℝ)-a)+1

lemma left (a : ℝ) (v : Heights n) (h : ∀ i ∉ I,v i = 0) :
    (∑ e ∈ path he,flow a e * v e.1) =
      ∑ i : I, (2*((i.val.1.val:ℝ)-a)+1)*v i.val := by
  unfold path
  rw [← sum_subset (s₁:=univ.image (pos he)) subset_union_left
    (fun e h₁ h₂ => ?_),sum_image (pos_inj he).injOn]
  · rfl
  rw [h e.1 (by
    intro hi
    obtain ⟨hx,hy⟩ := path_step he h₁
    apply h₂
    exact mem_image.mpr ⟨⟨e.1,hi⟩,mem_univ _, Prod.ext rfl (Prod.ext (Fin.ext hx) hy)⟩),mul_zero]

lemma right (a : ℝ) (v : Heights n) (h : ∀ i ∉ I,v i = 0) :
    (∑ e ∈ path he,flow a e * v e.2) =
      ∑ i : I, (2*((i.val.1.val:ℝ)-a)-1)*v i.val := by
  unfold path
  rw [← sum_subset (s₁:=univ.image (neg (I:=I))) subset_union_right
    (fun e h₁ h₂ => ?_),sum_image (neg_inj I).injOn]
  · apply sum_congr rfl
    intro i _
    simp only [flow,neg,Nat.cast_sub (limits i he).1,Nat.cast_one]
    ring
  rw [h e.2 (by
    intro hi
    obtain ⟨hx,hy⟩ := path_step he h₁
    apply h₂
    have hu : e.2.1.val - 1 = e.1.1.val := by omega
    exact mem_image.mpr ⟨⟨e.2,hi⟩,mem_univ _, Prod.ext (Prod.ext (Fin.ext hu) hy.symm) rfl⟩),
    mul_zero]

lemma divergence (a : ℝ) (v : Heights n) (h : ∀ i ∉ I,v i = 0) :
    (∑ e ∈ path he,flow a e * (v e.1-v e.2)) = 2 * ∑ i ∈ I,v i := by
  simp only [mul_sub,sum_sub_distrib]
  rw [left he a v h,right he a v h,←sum_sub_distrib,←sum_coe_sort I v,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

end StripFlow
end Debye.Pins
