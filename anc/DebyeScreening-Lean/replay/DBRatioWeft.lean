import DBRatioTerrace
import DBPinPlan
/-! Each charge vector in the sampling plan is exactly an invoice on a
finite family of patches. No disjointness inside that family is needed. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Trail
open Slits Pins
variable {n N R a h i j : ℕ} {c y x : Site n} 
  {d M Z V bK t A : ℝ} {H U : Finset (Site n)}
  {P : Vessel (Site n)} {D : RealBox (Site n)}


variable (T : Trail c N R a h) (ω : Token R)

lemma decomp {B : ℝ} (hi : i ≤ R.sqrt) (hb : 0 ≤ B) :
    ∃ α : Type, ∃ _ : Fintype α, ∃ f : α → Site n, ∃ q : α → Finset (Site n),
      (∀ j,T.Arm ω (f j)) ∧ (∀ j,∀ x∈q j,rangeOf (f j) x ≤ N) ∧
      T.track ω (i+1)=T.track ω i ∪ bank q ∧
      (T.g.toPlan T.q T.thick T.large hb).patch i ω = invoice f N B := by
  rcases lt_or_eq_of_le hi with hi|rfl
  · let j : Fin ((R/20)^2) := ω.1 ⟨i,hi.trans T.capacity⟩
    refine ⟨Unit,inferInstance,fun _=>T.g.pool.eye j,fun _=>T.g.pool.seen j,
      fun _=>.inl ⟨j,rfl⟩,fun _ x hx=>(T.g.sites j x hx).1,?_,?_⟩
    · simp [T.add ω hi,j,bank]
    · ext x
      simp [Pins.Plan.patch,hi,Garden.toPlan,invoice,j]
  · refine ⟨↥(T.q.centres ω.2),inferInstance,fun y=>y.val,fun y=>T.q.piece ω.2 y,
      fun y=>.inr (T.q.onRing ω.2 y.val y.property),
      fun y=>T.q.close ω.2 y.val y.property,?_,?_⟩
    · rw [T.last]
      congr 1
      rw [show T.ring ω.2=(T.q.centres ω.2).biUnion (T.q.piece ω.2)
        from (T.q.cover _).symm]
      ext x
      simp only [bank,mem_biUnion,mem_univ,true_and,Subtype.exists,exists_prop]
    · ext x
      simp only [Pins.Plan.patch,lt_self_iff_false,dite_eq_right,not_false_eq_true,Garden.toPlan]

lemma row (y:Site n) :
    ∃ u : ℕ,∀ j, ∀ x∈T.g.pool.seen j, rangeOf y x ≤ 4*N → x.2.val=u := by
  by_cases h : ∃ j,rangeOf y (T.g.pool.eye j) ≤ 5*N
  · obtain ⟨j,hj⟩ := h
    refine ⟨(T.g.pool.eye j).2.val,?_⟩
    intro k x hx hxy
    obtain ⟨hk,he⟩ := T.g.sites k x hx
    have ht := tri y x (T.g.pool.eye k)
    rw [sym x _] at ht
    have heq : k = j := by
      by_contra h'
      have hs := T.g.sep k j h'
      have ht' := tri (T.g.pool.eye k) y (T.g.pool.eye j)
      rw [sym _ y] at ht'
      have hN := T.thick
      omega
    rw [he,heq]
  · refine ⟨0,?_⟩
    intro k x hx hxy
    obtain ⟨hk,_⟩ := T.g.sites k x hx
    have ht := tri y x (T.g.pool.eye k)
    rw [sym x _] at ht
    exact False.elim (h ⟨k,by omega⟩)

private lemma rim (c x : Site n) (r : ℕ) (he : rangeOf c x=r) :
    x.1.val ∈ ({c.1.val+r,c.1.val-r}:Finset ℕ) ∨
    x.2.val ∈ ({c.2.val+r,c.2.val-r}:Finset ℕ) := by
  simp only [mem_insert,mem_singleton]
  unfold rangeOf Nat.dist at he
  omega

variable (X : Trail c N R 0 (8*R*N)) (Y : Trail c N R (4*R*N) (11*R*N))
    (w v : Token R)

lemma lines (y:Site n)
    (hu : ∀ x∈U,X.Marked w x ∨ Y.Marked v x) :
    ∃ L T : Finset ℕ,L.card + T.card ≤ 6 ∧
      ∀ x∈U,rangeOf y x ≤ 4*N → x.1.val∈L ∨ x.2.val∈T := by
  obtain ⟨p,hp⟩ := X.row y
  obtain ⟨q,hq⟩ := Y.row y
  have hz : ∃ r : ℕ, ∀ x,rangeOf y x ≤ 4*N →
      (rangeOf c x=8*R*N+w.2.val*N ∨ rangeOf c x=11*R*N+v.2.val*N) → rangeOf c x=r := by
    by_cases hs : ∃ x,rangeOf y x ≤ 4*N ∧ rangeOf c x=8*R*N+w.2.val*N
    · obtain ⟨x,hx,ha⟩ := hs
      refine ⟨_,fun z hz h => h.elim id fun hb => ?_⟩
      have h₁ := X.sep Y w v (.inr ha) (.inr hb)
      have h₂ := tri x y z
      rw [sym x y] at h₂
      have hN := X.thick
      omega
    · exact ⟨_,fun z hz h => h.resolve_left (fun e=>hs ⟨z,hz,e⟩)⟩
  obtain ⟨r,hr⟩ := hz
  refine ⟨{c.1.val+r,c.1.val-r},{p,q,c.2.val+r,c.2.val-r},?_,?_⟩
  · have h₁ : ({c.1.val+r,c.1.val-r}:Finset ℕ).card ≤ 2 :=
      (card_insert_le _ _).trans (by rw [card_singleton])
    have h₂ : ({p,q,c.2.val+r,c.2.val-r}:Finset ℕ).card ≤ 4 := by
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      exact (card_insert_le _ _).trans (by rw [card_singleton])
    omega
  intro x hx hxy
  have hr' (he : rangeOf c x=r) :
      x.1.val∈({c.1.val+r,c.1.val-r} : Finset ℕ) ∨
        x.2.val∈({p,q,c.2.val+r,c.2.val-r} : Finset ℕ) :=
    (rim c x r he).imp_right (fun h =>
      mem_insert_of_mem (mem_insert_of_mem h))
  rcases hu x hx with (⟨j,hj⟩|e)|(⟨j,hj⟩|e)
  · exact .inr (mem_insert.mpr (.inl (hp j x hj hxy)))
  · exact hr' (hr x hxy (.inl e))
  · exact .inr (mem_insert_of_mem (mem_insert.mpr (.inl (hq j x hj hxy))))
  · exact hr' (hr x hxy (.inr e))

end Debye.Grid.Trail

