import DBLiftParts
import Mathlib.Data.Int.Interval

/-! Integrating one component. The reference vertex is selected in the
rectangle, not in the observations. A vacant row and column give a common
zero, eliminating a possible additive integer in the stabilization step. -/
open Finset
noncomputable section
namespace Debye.Lift
open Grid Cross
variable {m : ℕ} {D Q : Rect m} {f : Data m} {i j : Site m} {C : Finset Cell}

lemma he_edge {a b y : Fin m} (ha : D.X.has a) (hb : D.X.has b)
    (hy : D.Y.has y) (he : a.val+1 = b.val) : ((a,y),(b,y)) ∈ D.edges :=
  in_edges.mpr ⟨Or.inl ⟨he,rfl⟩,⟨ha,hy⟩,hb,hy⟩

lemma ve_edge {a b x : Fin m} (ha : D.Y.has a) (hb : D.Y.has b)
    (hx : D.X.has x) (he : a.val+1 = b.val) : ((x,a),(x,b)) ∈ D.edges :=
  in_edges.mpr ⟨Or.inr ⟨rfl,he⟩,⟨hx,ha⟩,hx,hb⟩

lemma Rect.connected {α : Type*} (u : Site m → α)
    (hh : ∀ e ∈ D.edges, u e.2 = u e.1) (hi : D.has i) (hj : D.has j) : u i = u j := by
  exact (D.X.constancy (fun x => u (x,i.2))
    (fun _ _ ha hb he => hh _ (he_edge ha hb hi.2 he)) hi.1 hj.1).trans
    (D.Y.constancy (fun y => u (j.1,y)) (fun _ _ ha hb he => hh _ (ve_edge ha hb hj.1 he))
      hi.2 hj.2)

lemma grad_constant {u v : Pot m} (h : ∀ e ∈ D.edges, grad u e = grad v e)
    (hi : D.has i) (hj : D.has j) : u i - v i = u j - v j := by
  apply Rect.connected (fun k => u k - v k) _ hi hj
  intro e he
  have hh := h e he
  unfold grad at hh
  omega

lemma down_bound (u : Pot m) (h : ∀ e ∈ D.edges,grad u e = f e)
    (hi : D.has i) (hj : D.has j) : (u i - u j).toNat ≤ size f := by
  let S (e : Edge m) := Ico (min (u e.1) (u e.2)) (max (u e.1) (u e.2))
  have ht : Ico (u j) (u i) ⊆ D.edges.biUnion S := by
    intro k hk
    obtain ⟨a,b⟩ := mem_Ico.mp hk
    by_contra hc
    have he (e : Edge m) (he : e ∈ D.edges) : (u e.2 ≤ k) = (u e.1 ≤ k) := by
      have hu : k ∉ S e := fun ha => hc (mem_biUnion.mpr ⟨e,he,ha⟩)
      simp only [S,mem_Ico] at hu
      exact propext (by omega)
    have hq : (u i ≤ k) = (u j ≤ k) := Rect.connected (fun x => u x ≤ k) he hi hj
    exact (not_le.mpr b) (hq.symm ▸ a)
  rw [← Int.card_Ico]
  refine ((card_le_card ht).trans card_biUnion_le).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset (f:=fun e => (f e).natAbs) (subset_univ D.edges))
  refine sum_le_sum fun e he => ?_
  unfold S
  rw [Int.card_Ico,← h e he,grad]
  omega

lemma value_bound (u : Pot m) (h : ∀ e ∈ D.edges,grad u e = f e)
    (hi : D.has i) (hj : D.has j) : (u i - u j).natAbs ≤ size f := by
  have h₁ := down_bound u h hi hj
  have h₂ := down_bound u h hj hi
  omega

def refAxis (a : Axis m) (A : Finset ℕ) : Fin m :=
  if a.lo.val ∈ A then a.hi else a.lo

def corner (D : Rect m) (C : Finset Cell) : Site m :=
  (refAxis D.X (C.image Prod.fst),refAxis D.Y (C.image Prod.snd))

lemma in_ref (a : Axis m) (A : Finset ℕ) : a.has (refAxis a A) := by
  unfold refAxis; split
  · exact a.right
  · exact a.left

lemma in_corner (D : Rect m) (C : Finset Cell) : D.has (corner D C) :=
  ⟨in_ref _ _,in_ref _ _⟩

def Fits (D : Rect m) (C : Finset Cell) :=
  D.X.lo.val+C.card ≤ D.X.hi.val ∧ D.Y.lo.val+C.card ≤ D.Y.hi.val

def Free (C : Finset Cell) (i : Site m) :=
  i.1.val ∉ C.image Prod.fst ∧ i.2.val ∉ C.image Prod.snd

lemma free_axis (h : Connected C) (a : Axis m) (u : Cell → ℕ)
    (hu : ∀ x y, Adj x y → u y ≤ u x+1) (hs : a.lo.val+C.card ≤ a.hi.val) :
    (refAxis a (C.image u)).val ∉ C.image u := by
  unfold refAxis
  split
  · rename_i hl
    intro hh
    have := h.projection hu hl hh
    omega
  · assumption

lemma free_corner (h : Connected C) (hs : Fits D C) : Free C (corner D C) :=
  ⟨free_axis h _ _ (fun _ _ t => t.2.1) hs.1,
   free_axis h _ _ (fun _ _ t => t.2.2.2) hs.2⟩

def componentValue (D : Rect m) (f : Data m) (C : Finset Cell) (i : Site m) : ℤ :=
  primitive D (piece C f) i - primitive D (piece C f) (corner D C)

lemma component_grad (h : Flat D (piece C f)) {e : Edge m} (he : e ∈ D.edges) :
    grad (componentValue D f C) e = piece C f e := by
  unfold grad componentValue
  rw [sub_sub_sub_cancel_right]
  exact h.read he

lemma component_bound (h : Flat D (piece C f)) (hi : D.has i) :
    (componentValue D f C i).natAbs ≤ size (piece C f) :=
  value_bound _ (fun _ he => h.read he) hi (in_corner _ _)

lemma exterior (u : Pot m) (hc : Connected C) (hs : Fits D C)
    (hi : D.has i) (ho : cell i ∉ hull C)
    (hz : ∀ e ∈ D.edges, base e ∉ C → u e.2 = u e.1) : u i = u (corner D C) := by
  have hv {x a b : Fin m} (hx : D.X.has x) (h₁ : D.Y.has a) (h₂ : D.Y.has b)
      (ha : x.val ∉ C.image Prod.fst) : u (x,a) = u (x,b) :=
    D.Y.constancy (fun y => u (x,y))
      (fun _ _ ly ry le => hz _ (ve_edge ly ry hx le)
        (fun he => ha (mem_image_of_mem Prod.fst he))) h₁ h₂
  have hh {y a b : Fin m} (hy : D.Y.has y) (h₁ : D.X.has a) (h₂ : D.X.has b)
      (ha : y.val ∉ C.image Prod.snd) : u (a,y) = u (b,y) :=
    D.X.constancy (fun x => u (x,y))
      (fun _ _ lx rx le => hz _ (he_edge lx rx hy le)
        (fun he => ha (mem_image_of_mem Prod.snd he))) h₁ h₂
  have hj := in_corner D C
  have hf := free_corner hc hs
  by_cases hn : i.1.val ∈ C.image Prod.fst
  · have hn' : i.2.val ∉ C.image Prod.snd := fun h' => ho (mem_product.mpr ⟨hn,h'⟩)
    exact (hh hi.2 hi.1 hj.1 hn').trans (hv hj.1 hi.2 hj.2 hf.1)
  · exact (hv hi.1 hi.2 hj.2 hn).trans (hh hj.2 hi.1 hj.1 hf.2)

lemma component_zero (h : Flat D (piece C f)) (hc : Connected C) (hs : Fits D C)
    (hi : D.has i) (ho : cell i ∉ hull C) : componentValue D f C i = 0 := by
  unfold componentValue
  apply sub_eq_zero.mpr
  exact exterior _ hc hs hi ho (fun e he hn => sub_eq_zero.mp
    ((h.read he).trans (by simp [piece_apply,hn])))

end Debye.Lift
