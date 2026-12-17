import DBLiftRep

/-! Stabilization at the center by exact exchange, including domains
that share part of a physical boundary. -/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Lift
open Grid Cross

variable {m l : ℕ} {i : Site m} {d : Data m} {D Q : Rect m}
  {A B C U : Finset Cell}

lemma connected_part (hc : Connected C) (hs : C ⊆ B) (hu : U ∈ components B)
    {x : Cell} (hx : x ∈ C) (hx' : x ∈ U) : C ⊆ U := by
  intro y hy
  by_contra hn
  obtain ⟨a,_,b,hb,ha,hn',hab⟩ := hc (fun z => z ∈ U) x hx y hy hx' hn
  exact hn' (comp_step hu ha (hs hb) hab)

lemma extension (hc : C ∈ components A) (hs : A ⊆ B) :
    ∃ U ∈ components B, C ⊆ U := by
  obtain ⟨x,hx⟩ := comp_nonempty hc
  have hm := hs (comp_sub hc hx)
  have hu : component B x ∈ components B := mem_image_of_mem _ hm
  exact ⟨_,hu,connected_part (comp_connected hc) ((comp_sub hc).trans hs) hu hx (rooted hm)⟩

lemma shrinks (hu : U ∈ components B) (hs : A ⊆ B) (hc : U ⊆ A) :
    U ∈ components A := by
  obtain ⟨x,hx⟩ := comp_nonempty hu
  have hm := hc hx
  have ht : component A x ∈ components A := mem_image_of_mem _ hm
  have hh := rooted hm
  rwa [show U = component A x from Subset.antisymm
    (connected_part (comp_connected hu) hc ht hx hh)
    (connected_part (comp_connected ht) ((comp_sub ht).trans hs) hu hh hx)]

lemma near_union (hs : C ⊆ U) (h : C.Nonempty) (hu : Connected U)
    (hc : ∀ x ∈ C,Near C.card (cell i) x) : nearby i U := by
  intro y hy
  obtain ⟨x,hx⟩ := h
  have hm := connected_near hu (mem_hull (hs hx)) (mem_hull hy)
  have ht := hc x hx
  have := card_le_card hs
  unfold Near at hm ht ⊢
  omega

lemma union_defect {g f : Data m} (hf : f = best D.edges d) (hg : g = best Q.edges d)
    (hu : U ∈ components (occ f ∪ occ g)) (hn : nearby i U) : U ∈ defects i d := by
  subst f g
  have h₁ := local_cost hu (subset_union_left (s₁:=occ (best D.edges d)))
  have h₂ := local_cost hu (subset_union_right (s₂:=occ (best Q.edges d)))
  have h₃ := union_cost hu
  have h₄ := comp_animals (union_subset (occ_cells _) (occ_cells _)) hu
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨h₄,hn⟩,by omega⟩

lemma compare_value {f g : Data m} (hf : Flat D (piece U f)) (hg : Flat Q (piece U g))
    (h : piece U f = piece U g) (he : Q.edges ⊆ D.edges)
    (hu : Connected U) (hs : Fits D U) (ht : Fits Q U)
    (hk : ∀ j,Q.has j → D.has j) (hi : Q.has i) :
    componentValue D f U i = componentValue Q g U i := by
  have h₁ : ∀ e ∈ Q.edges,grad (componentValue D f U) e = grad (componentValue Q g U) e :=
    fun e ha => (component_grad hf (he ha)).trans ((congrFun h e).trans
      (component_grad hg ha).symm)
  have h₂ := grad_constant h₁ hi (in_corner Q U)
  have h₃ := component_zero hf hu hs (hk _ (in_corner Q U))
    (fun hx => (free_corner hu ht).1 (mem_product.mp hx).1)
  have h₄ : componentValue Q g U (corner Q U) = 0 := sub_self _
  rw [h₃,h₄,sub_self] at h₂
  exact sub_eq_zero.mp h₂

lemma joined (hm : l < m)
    (h : ∀ C ∈ defects i d, 4*C.card ≤ l)
    (hu : U ∈ components (occ (best (around i m).edges d) ∪ occ (best (around i l).edges d)))
    (hn : nearby i U) :
    U ∈ components (occ (best (around i m).edges d)) ∧
    U ∈ components (occ (best (around i l).edges d)) ∧
    componentValue (around i m) (best (around i m).edges d) U i =
      componentValue (around i l) (best (around i l).edges d) U i := by
  let D := around i m
  let Q := around i l
  let f := best D.edges d
  let g := best Q.edges d
  have ht := h U (union_defect rfl rfl hu hn)
  have hp := card_pos.mpr (comp_nonempty hu)
  have hk : Covers D Q U := by
    intro j _ x hx ha
    apply (around_iff i j l).mpr
    have hv := hn x hx
    unfold Adj at ha
    unfold Near at hv ⊢
    omega
  have he : Q.edges ⊆ D.edges := by
    change _ ⊆ (around i m).edges
    rw [all_edges]
    exact filter_subset _ _
  have hf : Flat D (piece U f) :=
    flat_cluster (flat_best D d) subset_union_left hu (covers_refl _ _)
  have hg : Flat Q (piece U g) :=
    flat_cluster (flat_best Q d) subset_union_right hu (covers_refl _ _)
  have hh : Flat D (piece U g) := flat_cluster (flat_best Q d) subset_union_right hu hk
  have hs : ∀ e ∈ slice m U, f e = g e :=
    swap he (covers_edges hk) hf.potential hh.potential
  have hu' : piece U f = piece U g := by
    ext e
    by_cases hx : base e ∈ U
    · simp only [piece_apply,hx,ite_true,hs e ((mem_slice e).mpr hx)]
    · simp [piece_apply,hx]
  have heq (x : Cell) (hx : x ∈ U) : x ∈ occ f ∧ x ∈ occ g := by
    have hv (e) (hb : base e = x) : f e = g e := hs e ((mem_slice e).mpr (hb.symm ▸ hx))
    rcases mem_union.mp (comp_sub hu hx) with ha|ha
    · refine ⟨ha,?_⟩
      obtain ⟨e,hn,hb⟩ := mem_occ.mp ha
      exact mem_occ.mpr ⟨e,(hv e hb).symm ▸ hn,hb⟩
    · refine ⟨?_,ha⟩
      obtain ⟨e,hn,hb⟩ := mem_occ.mp ha
      exact mem_occ.mpr ⟨e,(hv e hb) ▸ hn,hb⟩
  exact ⟨shrinks hu subset_union_left (fun x hx => (heq x hx).1),
    shrinks hu subset_union_right (fun x hx => (heq x hx).2),
    compare_value hf hg hu' he (comp_connected hu) (fitting (by omega))
      (fitting (by omega)) (fun j _ => full i j) (middle _ _)⟩

lemma stabilize (d : Data m) (i : Site m) (l : ℕ)
    (h : ∀ C ∈ defects i d, 4*C.card ≤ l) : R d i = Rl d i l := by
  by_cases hm : l < m
  · let D := around i m
    let Q := around i l
    let f := best D.edges d
    let g := best Q.edges d
    let S := (components (occ f)).filter fun C => componentValue D f C i ≠ 0
    let T := (components (occ g)).filter fun C => componentValue Q g C i ≠ 0
    have h₁ (c) (hc : c ∈ S) : c ∈ T ∧ componentValue D f c i = componentValue Q g c i := by
      obtain ⟨ha,hb⟩ := mem_filter.mp hc
      obtain ⟨u,hu,hs⟩ := extension ha (subset_union_left (s₂:=occ g))
      obtain ⟨ha',hb',he⟩ := joined hm h hu
        (near_union hs (comp_nonempty ha) (comp_connected hu) (active_near ha hb))
      obtain ⟨x,hx⟩ := comp_nonempty ha
      have hh := (comp_uniq ha hx).trans (comp_uniq ha' (hs hx)).symm
      subst u
      exact ⟨mem_filter.mpr ⟨hb',fun hz => hb (he.trans hz)⟩,he⟩
    have h₂ (c) (hc : c ∈ T) : c ∈ S := by
      obtain ⟨ha,hb⟩ := mem_filter.mp hc
      obtain ⟨u,hu,hs⟩ := extension ha (subset_union_right (s₁:=occ f))
      obtain ⟨ha',hb',he⟩ := joined hm h hu
        (near_union hs (comp_nonempty ha) (comp_connected hu) (active_near ha hb))
      obtain ⟨x,hx⟩ := comp_nonempty ha
      have hh := (comp_uniq ha hx).trans (comp_uniq hb' (hs hx)).symm
      subst u
      exact mem_filter.mpr ⟨ha',fun hz => hb (he.symm.trans hz)⟩
    have he : ∀ B : Rect m, total B d i =
        ∑ C ∈ (components (occ (best B.edges d))).filter
          (fun C => componentValue B (best B.edges d) C i ≠ 0),
            componentValue B (best B.edges d) C i := by
      intro B
      symm
      apply sum_subset (filter_subset _ _)
      intro c hc hn
      by_contra hh
      exact hn (mem_filter.mpr ⟨hc,hh⟩)
    change total D d i = total Q d i
    rw [he D,he Q]
    have hst : S = T := Subset.antisymm (fun _ hc => (h₁ _ hc).1) (fun _ hc => h₂ _ hc)
    have hv (c) (hc : c ∈ T) : componentValue D f c i = componentValue Q g c i := (h₁ _ (h₂ _ hc)).2
    exact sum_congr hst hv
  · have hs (x : Fin m) : interval x m = interval x l := by
      simp only [interval]
      congr 1 <;> apply Fin.ext <;> dsimp <;> omega
    unfold R Rl around
    rw [hs,hs]

end Debye.Lift

#print axioms Debye.Lift.stabilize
#print axioms Debye.Lift.R_shift
#print axioms Debye.Lift.Rlsize
