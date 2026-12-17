import DBLiftRect

/-! Project occupied bonds to their starting sites. Star-neighbor components
in these sites contain whole elementary circulations. -/
open Finset
noncomputable section
namespace Debye.Lift
open Grid Cross

variable {m : ℕ}
def base (e : Edge m) := cell e.1
def slice (m : ℕ) (C : Finset Cell) := univ.filter (fun e : Edge m => base e ∈ C)
def piece (C : Finset Cell) (f : Data m) := mask (slice m C) f
def occ (f : Data m) := (univ.filter (fun e : Edge m => f e ≠ 0)).image base
def load (d : Data m) (C : Finset Cell) : ℕ :=
  ∑ e ∈ (bonds m).filter (fun e => base e ∈ C), (d e).natAbs

variable {C B : Finset Cell} {D Q : Rect m} {f d : Data m}

@[simp] lemma mem_slice (e : Edge m) : e ∈ slice m C ↔ base e ∈ C := by simp [slice]

lemma piece_apply (C : Finset Cell) (f : Data m) (e : Edge m) :
    piece C f e = if base e ∈ C then f e else 0 := by simp [piece,mask]

lemma mem_occ {x : Cell} : x ∈ occ f ↔ ∃ e, f e ≠ 0 ∧ base e = x := by
  simp only [occ,mem_image,mem_filter,mem_univ,true_and]

lemma base_occ {e : Edge m} (h : f e ≠ 0) : base e ∈ occ f := mem_occ.mpr ⟨_,h,rfl⟩

lemma flat_best (D : Rect m) (d : Data m) : Flat D (best D.edges d) := by
  intro x u y v hx hu hy hv he hf
  have h₁ : ((x,y),(u,y)) ∈ D.edges :=
    in_edges.mpr ⟨Or.inl ⟨he,rfl⟩,⟨hx,hy⟩,hu,hy⟩
  have h₂ : ((u,y),(u,v)) ∈ D.edges :=
    in_edges.mpr ⟨Or.inr ⟨rfl,hf⟩,⟨hu,hy⟩,hu,hv⟩
  have h₃ : ((x,y),(x,v)) ∈ D.edges :=
    in_edges.mpr ⟨Or.inr ⟨rfl,hf⟩,⟨hx,hy⟩,hx,hv⟩
  have h₄ : ((x,v),(u,v)) ∈ D.edges :=
    in_edges.mpr ⟨Or.inl ⟨he,rfl⟩,⟨hx,hv⟩,hu,hv⟩
  rw [best_in h₁,best_in h₂,best_in h₃,best_in h₄]
  simp only [grad]
  ring

def Covers (D Q : Rect m) (C : Finset Cell) :=
  ∀ j : Site m, D.has j → ∀ x ∈ C, Adj x (cell j) → Q.has j

lemma covers_refl (D : Rect m) (C : Finset Cell) : Covers D D C :=
  fun _ hj _ _ _ => hj

lemma covers_edges (h : Covers D Q C) :
    ∀ e ∈ D.edges, e ∈ slice m C → e ∈ Q.edges := by
  intro e he hc
  obtain ⟨hs,ha,hb⟩ := in_edges.mp he
  have hm := mem_slice _ |>.mp hc
  refine in_edges.mpr ⟨hs,h e.1 ha _ hm ?_,h e.2 hb _ hm ?_⟩
  · simp [Adj,base]
  · unfold step at hs
    simp only [base,Adj,cell]
    omega

lemma flat_cluster (hf : Flat Q f) (ho : occ f ⊆ B)
    (hc : C ∈ components B) (hk : Covers D Q C) : Flat D (piece C f) := by
  intro x u y v hx hu hy hv he ht
  let T := ({cell (x,y),cell (u,y),cell (x,v)} : Finset Cell)
  by_cases h : ∃ z ∈ T, z ∈ C
  · obtain ⟨z,hz,hc'⟩ := h
    have had : Adj z (cell (x,y)) ∧ Adj z (cell (u,y)) ∧
        Adj z (cell (x,v)) ∧ Adj z (cell (u,v)) := by
      simp only [T,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> simp only [Adj,cell] <;> omega
    have hp (e : Edge m) (ha : Adj z (base e)) : piece C f e = f e := by
      rw [piece_apply]
      by_cases hn : f e = 0
      · simp [hn]
      · exact ite_eq_left (comp_step hc hc' (ho (base_occ hn)) ha)
    rw [hp ((x,y),(u,y)) had.1,hp ((u,y),(u,v)) had.2.1,
      hp ((x,y),(x,v)) had.1,hp ((x,v),(u,v)) had.2.2.1]
    have hxy := hk (x,y) ⟨hx,hy⟩ _ hc' had.1
    have huv := hk (u,v) ⟨hu,hv⟩ _ hc' had.2.2.2
    exact hf x u y v hxy.1 huv.1 hxy.2 huv.2 he ht
  · push Not at h
    have hxy := h (cell (x,y)) (by simp [T])
    have huy := h (cell (u,y)) (by simp [T])
    have hxv := h (cell (x,v)) (by simp [T])
    simp only [piece_apply,base,hxy,huy,hxv,ite_false,add_zero]

lemma local_cost (hc : C ∈ components B) (ho : occ (best D.edges d) ⊆ B) :
    size (piece C (best D.edges d)) ≤ 2 * load d C := by
  have hp := (flat_cluster (flat_best D d) ho hc (covers_refl D C)).potential
  refine (removal (T:=slice m C) hp).trans (Nat.mul_le_mul_left _ ?_)
  have hs : slice m C ∩ D.edges ⊆ (bonds m).filter (fun e => base e ∈ C) := by
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_inter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp h₂).1,(mem_slice _).mp h₁⟩
  unfold size load
  simp only [mask,apply_ite Int.natAbs,Int.natAbs_zero,← sum_filter,filter_mem_eq_inter,
    univ_inter]
  exact sum_le_sum_of_subset hs

lemma occ_count (C : Finset Cell) (f : Data m) :
    (C ∩ occ f).card ≤ size (piece C f) := by
  let S := univ.filter (fun e : Edge m => piece C f e ≠ 0)
  have hs : C ∩ occ f ⊆ S.image base := by
    intro z hz
    obtain ⟨hz,hh⟩ := mem_inter.mp hz
    obtain ⟨e,hn,rfl⟩ := mem_occ.mp hh
    exact mem_image.mpr ⟨e,by simp [S,piece_apply,hz,hn],rfl⟩
  calc
    _ ≤ S.card := (card_le_card hs).trans card_image_le
    _ = ∑ _e ∈ S, 1 := by simp
    _ ≤ ∑ e ∈ S,(piece C f e).natAbs := sum_le_sum fun e he =>
      Int.natAbs_pos.mpr (mem_filter.mp he).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ S)

lemma union_cost {g : Data m}
    (hc : C ∈ components (occ f ∪ occ g)) :
    C.card ≤ size (piece C f) + size (piece C g) := by
  have hs : C ⊆ C ∩ occ f ∪ C ∩ occ g := by
    intro z hz
    rcases mem_union.mp (comp_sub hc hz) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hz,h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hz,h⟩)
  exact ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add (occ_count _ _) (occ_count _ _))

end Debye.Lift
