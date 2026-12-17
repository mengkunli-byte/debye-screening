import DBPath

/-!
# Finite star components and their axis-parallel hulls

The hull is only a coordinate product. Hulls may overlap. This avoids
assuming any ordering of the holes of a planar set.
-/
noncomputable section
open Finset
namespace Debye.Cross

lemma Adj.sym {u v : Cell} (h : Adj u v) : Adj v u :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

def hull (C : Finset Cell) := C.image Prod.fst ×ˢ C.image Prod.snd

lemma mem_hull {C : Finset Cell} {u : Cell} (hu : u ∈ C) : u ∈ hull C :=
  mem_product.mpr ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hu⟩

lemma hull_area (C : Finset Cell) : (hull C).card ≤ C.card^2 := by
  rw [hull,card_product,sq]
  exact Nat.mul_le_mul card_image_le card_image_le

lemma Connected.projection {C : Finset Cell} (hc : Connected C)
    {f : Cell → ℕ} (hf : ∀ u v, Adj u v → f v ≤ f u + 1)
    {a b : ℕ} (ha : a ∈ C.image f) (hb : b ∈ C.image f) :
    b+1 ≤ a+C.card := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  have hi : Icc (f u) (f v) ⊆ C.image f := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    rcases eq_or_lt_of_le h₁ with rfl|h
    · exact mem_image_of_mem _ hu
    obtain ⟨x,_,y,hy,hx,hn,hxy⟩ := hc (fun z => f z < j) u hu v hv h (not_lt.mpr h₂)
    exact mem_image.mpr ⟨y,hy,by have := hf x y hxy; omega⟩
  have h := (card_le_card hi).trans card_image_le
  rw [Nat.card_Icc] at h
  omega

lemma Connected.diam {C : Finset Cell} (hc : Connected C) {u v : Cell}
    (hu : u ∈ hull C) (hv : v ∈ hull C) :
    v.1+1 ≤ u.1+C.card ∧ v.2+1 ≤ u.2+C.card :=
  ⟨hc.projection (f:=Prod.fst) (fun _ _ h => h.2.1) (mem_product.mp hu).1 (mem_product.mp hv).1,
   hc.projection (f:=Prod.snd) (fun _ _ h => h.2.2.2) (mem_product.mp hu).2 (mem_product.mp hv).2⟩

lemma Connected.real_diam {C : Finset Cell} (hc : Connected C) {u v : Cell}
    (hu : u ∈ C) (hv : v ∈ C) : dist u v ≤ C.card := by
  obtain ⟨hx,hy⟩ := hc.diam (mem_hull hu) (mem_hull hv)
  obtain ⟨hx',hy'⟩ := hc.diam (mem_hull hv) (mem_hull hu)
  apply max_le <;> rw [abs_sub_le_iff] <;> constructor <;> rw [sub_le_iff_le_add]
  · exact_mod_cast (show u.1 ≤ C.card+v.1 by omega)
  · exact_mod_cast (show v.1 ≤ C.card+u.1 by omega)
  · exact_mod_cast (show u.2 ≤ C.card+v.2 by omega)
  · exact_mod_cast (show v.2 ≤ C.card+u.2 by omega)

def closed (C : Finset Cell) (P : Cell → Prop) :=
  ∀ x ∈ C, ∀ y ∈ C, P x → Adj x y → P y

def linked (C : Finset Cell) (x y : Cell) :=
  ∀ P : Cell → Prop, P x → closed C P → P y

variable {B C D : Finset Cell} {x y z : Cell}

lemma linked.rfl (B : Finset Cell) (x : Cell) : linked B x x := fun _ h _ => h
lemma linked.edge (hx : x ∈ B) (hy : y ∈ B) (he : Adj x y) : linked B x y :=
  fun _ h hc => hc _ hx _ hy h he
lemma linked.trans (h : linked B x y) (g : linked B y z) : linked B x z :=
  fun _ hx hc => g _ (h _ hx hc) hc
lemma linked.symm (h : linked B x y) : linked B y x := by
  intro P hy hc
  by_contra hx
  exact (h (fun z => ¬ P z) hx fun a ha b hb hna he hpb => hna (hc b hb a ha hpb he.sym)) hy

open scoped Classical in
def component (B : Finset Cell) (x : Cell) := B.filter (linked B x)

def components (B : Finset Cell) := B.image (component B)

lemma mem_component : y ∈ component B x ↔ y ∈ B ∧ linked B x y := by
  classical
  exact mem_filter

lemma rooted (h : x ∈ B) : x ∈ component B x := mem_component.mpr ⟨h,linked.rfl B x⟩

lemma component_eq (h : linked B x y) : component B x = component B y := by
  ext z
  simp only [mem_component]
  exact and_congr_right' ⟨fun g => h.symm.trans g,fun g => h.trans g⟩

lemma comp_sub (h : C ∈ components B) : C ⊆ B := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact fun _ hx => (mem_component.mp hx).1

lemma comp_nonempty (h : C ∈ components B) : C.Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact ⟨x,rooted hx⟩

lemma comp_uniq (h : C ∈ components B) (hx : x ∈ C) : C = component B x := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  exact component_eq (mem_component.mp hx).2

lemma comp_disjoint (h : C ∈ components B) (h' : D ∈ components B) (hne : C ≠ D) :
    Disjoint C D := by
  rw [disjoint_left]
  exact fun _ hx hx' => hne ((comp_uniq h hx).trans (comp_uniq h' hx').symm)

lemma comp_step (h : C ∈ components B) (hx : x ∈ C) (hy : y ∈ B) (ha : Adj x y) :
    y ∈ C := by
  rw [comp_uniq h hx]
  exact mem_component.mpr ⟨hy,linked.edge (comp_sub h hx) hy ha⟩

lemma comp_connected (h : C ∈ components B) : Connected C := by
  intro P u hu v hv hpu hpv
  by_contra hn
  have hcl : closed B (fun t => t ∈ C ∧ P t) := by
    intro t _ s hs ht he
    have hm := comp_step h ht.1 hs he
    exact ⟨hm,by by_contra hx; exact hn ⟨t,ht.1,s,hm,ht.2,hx,he⟩⟩
  have hl : linked B u v := (mem_component.mp ((comp_uniq h hu) ▸ hv)).2
  exact hpv (hl _ ⟨hu,hpu⟩ hcl).2

/-- Bad cells used by disjoint listed components are all distinct. -/
lemma parts_area (J : Finset (Finset Cell)) (hj : J ⊆ components B) :
    (J.biUnion id).card = ∑ C ∈ J, C.card := by
  apply card_biUnion
  intro C hC D hD hne
  exact comp_disjoint (hj hC) (hj hD) hne

end Debye.Cross
