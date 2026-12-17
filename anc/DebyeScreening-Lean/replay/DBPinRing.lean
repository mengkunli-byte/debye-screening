import DBRatioDistance

/-! Each radius is covered by groups of sites in a common N-grid cell.
The cell cannot meet two different radii. The same coarse cells give
an overlap bound even after the groups are enlarged. -/
open Finset
noncomputable section
namespace Debye.Pins
open Grid Slits
variable {n N R h : ℕ}

structure RingCover (c : Site n) (N R h : ℕ) where
  centres : Fin R → Finset (Site n)
  piece : Fin R → Site n → Finset (Site n)
  onRing : ∀ j, ∀ y ∈ centres j, rangeOf c y = h+j.val*N
  self_mem : ∀ j, ∀ y ∈ centres j, y ∈ piece j y
  close : ∀ j, ∀ y ∈ centres j, ∀ x ∈ piece j y, rangeOf y x ≤ N
  cover : ∀ j, (centres j).biUnion (piece j) =
      univ.filter (fun i => rangeOf c i = h+j.val*N)
  overlap : ∀ p, (∑ j, ((centres j).filter (fun y => rangeOf y p ≤ 6*N)).card) ≤ 169

namespace RingCover
lemma piece_ne {c : Site n} (P : RingCover c N R h) (j : Fin R) {y : Site n}
    (hy : y ∈ P.centres j) : (P.piece j y).Nonempty := ⟨y,P.self_mem j y hy⟩

def bin (N : ℕ) (i : Site n) : ℕ × ℕ := (i.1.val/N,i.2.val/N)

private lemma short (hN:0<N) (a b : ℕ) (he : a/N=b/N) : Nat.dist a b < N := by
  have h₁ := Nat.lt_mul_div_succ a hN
  have h₂ := Nat.lt_mul_div_succ b hN
  have h₃ := Nat.mul_div_le a N
  have h₄ := Nat.mul_div_le b N
  rw [he,Nat.mul_succ] at h₁
  rw [he] at h₃
  rw [Nat.mul_succ] at h₂
  unfold Nat.dist
  omega

private lemma diameter (hN:0<N) {x y:Site n} (he : bin N x=bin N y) : rangeOf x y < N :=
  max_lt (short hN _ _ (congrArg Prod.fst he)) (short hN _ _ (congrArg Prod.snd he))

private lemma slots (hN:0<N) (c : Site n) {x y:Site n} (he : bin N x=bin N y)
    {a b:ℕ} (ha : rangeOf c x=h+a*N) (hb : rangeOf c y=h+b*N) : a = b := by
  have ht (a b z:ℕ) : Nat.dist a b < N → Nat.dist z b < Nat.dist z a + N := by
    unfold Nat.dist;omega
  have move (u v:Site n) (hh : bin N u = bin N v) : rangeOf c v < rangeOf c u + N := by
    obtain ⟨hu,hv⟩ := max_lt_iff.mp (diameter hN hh)
    exact max_lt ((ht _ _ c.1.val hu).trans_le (Nat.add_le_add_right (le_max_left _ _) _))
      ((ht _ _ c.2.val hv).trans_le (Nat.add_le_add_right (le_max_right _ _) _))
  have hu := move x y he
  have hv := move y x he.symm
  rcases lt_trichotomy a b with h|h|h
  · have ht := Nat.mul_le_mul_right N (Nat.succ_le_iff.mpr h)
    rw [Nat.succ_mul] at ht
    omega
  · exact h
  · have ht := Nat.mul_le_mul_right N (Nat.succ_le_iff.mpr h)
    rw [Nat.succ_mul] at ht
    omega

private def span (N x:ℕ) := Icc (x/N-6) (x/N+6)

private lemma span_mem (hN : 0<N) (a b : ℕ) (h : Nat.dist a b ≤ 6*N) :
    a/N ∈ span N b := by
  unfold Nat.dist at h
  have h₁ := Nat.div_le_div_right (c:=N) (show a ≤ b+6*N by omega)
  have h₂ := Nat.div_le_div_right (c:=N) (show b ≤ a+6*N by omega)
  rw [Nat.add_mul_div_right _ _ hN] at h₁ h₂
  exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr h₂,h₁⟩

private lemma bounded {c:Site n} (hN : 0<N) (p : Site n) (A : Fin R → Finset (Site n))
    (ha : ∀ j, ∀ y ∈ A j, rangeOf y p ≤ 6*N)
    (hb : ∀ j, ∀ y ∈ A j, rangeOf c y = h+j.val*N)
    (hc : ∀ j, Set.InjOn (bin (n:=n) N) ↑(A j)) :
    (∑ j,(A j).card) ≤ 169 := by
  let J (j : Fin R) := (A j).image (bin N)
  have hJ : (↑(univ:Finset (Fin R)) : Set (Fin R)).PairwiseDisjoint J := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,heu⟩ := mem_image.mp hx
    obtain ⟨v,hv,hev⟩ := mem_image.mp hy
    exact hne (Fin.ext (slots hN c (heu.trans hev.symm) (hb i u hu) (hb j v hv)))
  have hS : univ.biUnion J ⊆ span N p.1.val ×ˢ span N p.2.val := by
    intro x hx
    obtain ⟨j,_,hy⟩ := mem_biUnion.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (ha j u hu)
    exact mem_product.mpr ⟨span_mem hN _ _ h₁,span_mem hN _ _ h₂⟩
  have hK := card_le_card hS
  rw [card_biUnion hJ,card_product] at hK
  have hu (j : Fin R) : (J j).card = (A j).card := card_image_iff.mpr (hc j)
  simp_rw [hu] at hK
  have hw (a:ℕ) : (span N a).card ≤ 13 := by rw [span,Nat.card_Icc];omega
  exact hK.trans (Nat.mul_le_mul (hw _) (hw _))

theorem exist (c:Site n) (hN:0<N) (R h:ℕ) : Nonempty (RingCover c N R h) := by
  classical
  have : Nonempty (Site n) := ⟨c⟩
  let S (j : Fin R) := univ.filter (fun x : Site n => rangeOf c x = h+j.val*N)
  let g (j : Fin R) := Function.invFunOn (bin (n:=n) N) ↑(S j)
  let A (j : Fin R) := (S j).filter fun y => g j (bin N y) = y
  let X (j : Fin R) (y:Site n) := (S j).filter fun x => bin N x = bin N y
  have ha : ∀j, ∀ y ∈ A j, rangeOf c y=h+j.val*N :=
    fun _ _ hy => (mem_filter.mp (mem_filter.mp hy).1).2
  refine ⟨⟨A,X,ha,fun j y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,rfl⟩,
    fun _ _ _ _ hx => (diameter hN (mem_filter.mp hx).2.symm).le,?_,?_⟩⟩
  · intro j
    apply Subset.antisymm
    · exact biUnion_subset.mpr fun y _ => filter_subset _ _
    · intro x hx
      obtain ⟨he,hg⟩ : g j (bin N x) ∈ S j ∧ bin N (g j (bin N x)) = bin N x :=
        Function.invFunOn_pos (s:=↑(S j)) (f:=bin (n:=n) N) ⟨x,hx,rfl⟩
      exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨he,congrArg (g j) hg⟩,
        mem_filter.mpr ⟨hx,hg.symm⟩⟩
  · intro p
    apply bounded (c:=c) (h:=h) hN p
    · exact fun _ _ hy => (mem_filter.mp hy).2
    · exact fun j y hy => ha j y (mem_filter.mp hy).1
    · intro j x hx y hy he
      have hx' : g j (bin N x) = x := (mem_filter.mp (mem_filter.mp hx).1).2
      have hy' : g j (bin N y) = y := (mem_filter.mp (mem_filter.mp hy).1).2
      exact hx'.symm.trans ((congrArg (g j) he).trans hy')

end RingCover
end Debye.Pins
