import DBPinGarden
import DBPinRing
import DBPinEstimate
import DBPinDraw
/- The ordered, without-replacement traces, including the final closed contour. -/
open Finset
noncomputable section
namespace Debye.Grid
open Slits Pins
variable {n N R a h : ℕ} {c : Site n}

structure Trail (c:Site n) (N R a h:ℕ) where
  g : Garden c N R a
  q : RingCover c N R h
  large : 10000 ≤ R

abbrev Token (R:ℕ) := Pins.Sample ((R/20)^2) (Fin R)

namespace Trail
variable (T : Trail c N R a h) (w : Token R) {i : ℕ}

include T in
lemma capacity : R.sqrt < (R/20)^2 := by
  have hR := T.large
  have h₁ : 500 ≤ R/20 := by omega
  have h₂ : R < 20*(R/20)+20 := by omega
  exact lt_of_le_of_lt (Nat.sqrt_le_self R) (by nlinarith [Nat.mul_le_mul_right (R/20) h₁])

def ring (_T : Trail c N R a h) (j : Fin R) : Finset (Site n) :=
  univ.filter (fun x=>rangeOf c x=h+j.val*N)

def track (i : ℕ) : Finset (Site n) :=
  univ.filter (fun x => (∃ j : Fin ((R/20)^2), j.val < i ∧ j.val < R.sqrt ∧
    x ∈ T.g.pool.seen (w.1 j)) ∨ (R.sqrt < i ∧ x ∈ T.ring w.2))

lemma mem_track {x : Site n} : x ∈ T.track w i ↔
    (∃ j : Fin ((R/20)^2), j.val < i ∧ j.val < R.sqrt ∧ x ∈ T.g.pool.seen (w.1 j))
      ∨ (R.sqrt < i ∧ x ∈ T.ring w.2) := by simp only [track,mem_filter,mem_univ,true_and]

lemma zero : T.track w 0 = ∅ := by ext; simp [mem_track]

lemma mem (hi : i≤R.sqrt) (j : Fin i) :
    T.g.pool.seen (w.1 (Fin.castLE (hi.trans T.capacity.le) j)) ⊆ T.track w i := by
  exact fun _ hj => (T.mem_track w).mpr (.inl ⟨_,j.isLt,j.isLt.trans_le hi,hj⟩)

lemma ne (hi : 0 < i) : (T.track w i).Nonempty := by
  have hp := Nat.sqrt_pos.mpr (show 0<R by have := T.large;omega)
  let j : Fin ((R/20)^2) := ⟨0,T.g.pool.large⟩
  exact (T.g.pool.seen_ne (w.1 j)).mono
    (fun _ hj => (T.mem_track w).mpr (.inl ⟨j,hi,hp,hj⟩))

lemma add (hi : i<R.sqrt) : T.track w (i+1) =
    T.track w i ∪ T.g.pool.seen (w.1 ⟨i,hi.trans T.capacity⟩) := by
  ext y
  rw [mem_union,mem_track,mem_track]
  constructor
  · rintro (⟨j,hj,hj',hx⟩|⟨h',_⟩)
    · by_cases e : j.val = i
      · exact Or.inr ((show j=⟨i,hi.trans T.capacity⟩ from Fin.ext e) ▸ hx)
      · exact Or.inl (.inl ⟨j,by omega,hj',hx⟩)
    · omega
  · rintro ((⟨j,hj,hj',hx⟩|⟨h',_⟩)|hx)
    · exact Or.inl ⟨j,by omega,hj',hx⟩
    · omega
    · exact Or.inl ⟨⟨i,hi.trans T.capacity⟩,Nat.lt_succ_self _,hi,hx⟩

lemma first : T.track w 1 = T.g.pool.seen (w.1 ⟨0,T.g.pool.large⟩) := by
  have hp := Nat.sqrt_pos.mpr (show 0<R by have := T.large;omega)
  simpa only [T.zero w,empty_union] using T.add w hp

lemma last : T.track w (R.sqrt+1) = T.track w R.sqrt ∪ T.ring w.2 := by
  ext y
  simp only [mem_track,mem_union,lt_self_iff_false,Nat.lt_succ_self,false_and,true_and,or_false]
  constructor
  · rintro (⟨j,_,hj,hx⟩|hx)
    · exact Or.inl ⟨j,hj,hj,hx⟩
    · exact Or.inr hx
  · rintro (⟨j,hj,hj',hx⟩|hx)
    · exact Or.inl ⟨j,by omega,hj',hx⟩
    · exact Or.inr hx

lemma complete : T.ring w.2 ⊆ T.track w (R.sqrt+1) := by rw [T.last]; exact subset_union_right

lemma past {w v : Token R} (hi : i ≤ R.sqrt) (hp : Past i w v) :
    T.track w i = T.track v i := by
  ext x
  simp only [mem_track,not_lt.mpr hi,false_and,or_false]
  constructor
  · rintro ⟨j,hj,hl,hx⟩
    exact ⟨j,hj,hl,(hp j hj) ▸ hx⟩
  · rintro ⟨j,hj,hl,hx⟩
    exact ⟨j,hj,hl,(hp j hj).symm ▸ hx⟩

end Trail
end Debye.Grid
