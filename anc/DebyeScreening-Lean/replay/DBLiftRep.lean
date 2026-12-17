import DBLiftPotential
import DBAnimalMoment

/-! A translation-equivariant lift up to a common integer, and a local
representative indexed by a truncated Chebyshev neighborhood. -/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Lift
open Grid Cross
variable {m : ℕ} {C : Finset Cell} {f d : Data m} {i : Site m} {D : Rect m}

def total (D : Rect m) (d : Data m) (i : Site m) : ℤ :=
  ∑ C ∈ components (occ (best D.edges d)), componentValue D (best D.edges d) C i

def Rl (d : Data m) (i : Site m) (l : ℕ) : ℤ := total (around i l) d i
def R (d : Data m) (i : Site m) : ℤ := Rl d i m

lemma total_grad {e : Edge m} (he : e ∈ D.edges) : grad (total D d) e = best D.edges d e := by
  let g := best D.edges d
  have hx (c) (hc : c ∈ components (occ g)) :
      grad (componentValue D g c) e = piece c g e :=
    component_grad (flat_cluster (flat_best _ _) (Subset.refl _) hc (covers_refl _ _)) he
  have hg : grad (total D d) e = ∑ c ∈ components (occ g),piece c g e := by
    unfold grad total
    rw [← sum_sub_distrib]
    exact sum_congr rfl hx
  rw [hg]
  by_cases ht : g e = 0
  · change _ = g e
    simp [piece_apply,ht]
  · have hv := base_occ ht
    have hmem : component (occ g) (base e) ∈ components (occ g) := mem_image_of_mem _ hv
    rw [sum_eq_single_of_mem (component (occ g) (base e)) hmem
      (fun c hc hn => ?_)]
    · rw [piece_apply,ite_eq_left (rooted hv)]
    · rw [piece_apply,ite_eq_right (fun h => hn (comp_uniq hc h))]

lemma R_grad {e : Edge m} (he : e ∈ bonds m) : grad (R d) e = best (bonds m) d e := by
  have hh := total_grad (D:=around e.1 m) (d:=d) (e:=e) (by rw [all_edges];exact he)
  rw [all_edges] at hh
  simpa only [grad,R,Rl,all_eq e.2 e.1] using hh

lemma R_shift (d : Data m) (p : Pot m) :
    ∃ u : ℤ, ∀ i, R (d-grad p) i = R d i - p i + u := by
  by_cases hm : Nonempty (Site m)
  · obtain ⟨i⟩ := hm
    let D := around i m
    let P := R d - p
    have hh (e) (he : e ∈ D.edges) : grad (R (d-grad p)) e = grad P e := by
      rw [show D.edges = bonds m from all_edges _] at he
      rw [R_grad he,shift (bonds m) d (d-grad p) p (fun _ _ => rfl) e he,← R_grad he]
      simp only [grad,P,Pi.sub_apply];ring
    refine ⟨R (d-grad p) i - P i,fun j => ?_⟩
    have ht := grad_constant hh (full i j) (full i i)
    change _ = P j + _
    omega
  · exact ⟨0,fun i => (hm ⟨i⟩).elim⟩

lemma Rl_local (d d' : Data m) (i : Site m) (l : ℕ)
    (h : ∀ e ∈ (around i l).edges,d e = d' e) : Rl d i l = Rl d' i l := by
  unfold Rl total
  rw [local_eq _ d d' h]

lemma Rl_zero (d : Data m) (i : Site m) : Rl d i 0 = 0 := by
  have he : (around i 0).edges = ∅ := by
    ext e
    simp only [in_edges,around_iff,Near,step,cell,notMem_empty,iff_false]
    omega
  have hz : best ∅ d = 0 := funext fun e => best_out (notMem_empty _) _
  simp [Rl,total,he,hz,occ,components]

def allCells (m : ℕ) := univ.image (cell (m:=m))

def nearby (i : Site m) (C : Finset Cell) :=
  ∀ x ∈ C, Near (2*C.card) (cell i) x

def candidates (i : Site m) := (animals (allCells m)).filter (nearby i)
def defects (i : Site m) (d : Data m) :=
  (candidates i).filter fun C => C.card ≤ 4 * load d C

lemma occ_cells (f : Data m) : occ f ⊆ allCells m := by
  intro z hz
  obtain ⟨e,_,rfl⟩ := mem_occ.mp hz
  exact mem_image_of_mem _ (mem_univ _)

lemma connected_near (h : Connected C) {x y : Cell} (hx : x ∈ hull C)
    (hy : y ∈ hull C) : Near C.card x y := by
  obtain ⟨h₁,h₂⟩ := h.diam hx hy
  obtain ⟨h₃,h₄⟩ := h.diam hy hx
  unfold Near
  omega

lemma extent (x : Fin m) (l : ℕ) :
    (interval x l).lo.val + min l (m-1) ≤ (interval x l).hi.val := by
  simp only [interval];omega

lemma fitting {l : ℕ} (h : C.card ≤ min l (m-1)) : Fits (around i l) C :=
  ⟨(Nat.add_le_add_left h _).trans (extent i.1 l),
   (Nat.add_le_add_left h _).trans (extent i.2 l)⟩

lemma active_near {l : ℕ} (hc : C ∈ components (occ (best (around i l).edges d)))
    (ha : componentValue (around i l) (best (around i l).edges d) C i ≠ 0) :
    ∀ x ∈ C, Near C.card (cell i) x := by
  have hh := comp_connected hc
  by_cases hn : C.card ≤ min l (m-1)
  · have hf := flat_cluster (flat_best _ _) (Subset.refl _) hc (covers_refl _ _)
    have hm : cell i ∈ hull C := by
      by_contra ho
      exact ha (component_zero hf hh (fitting hn) (middle i l) ho)
    exact fun _ hx => connected_near hh hm (mem_hull hx)
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_occ.mp (comp_sub hc hx)
    have hu : e ∈ (around i l).edges := by
      by_contra ht
      exact he (best_out ht d)
    have hs := (around_iff _ _ _).mp (in_edges.mp hu).2.1
    simp only [Near,base,cell] at hs ⊢
    omega

lemma active_defect {l : ℕ} (hc : C ∈ components (occ (best (around i l).edges d)))
    (ha : componentValue (around i l) (best (around i l).edges d) C i ≠ 0) :
    C ∈ defects i d := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨comp_animals (occ_cells _) hc,?_⟩,?_⟩
  · intro x hx
    have := active_near hc ha x hx
    unfold Near at this ⊢;omega
  · have hs := local_cost hc (Subset.refl _)
    have ht := occ_count C (best (around i l).edges d)
    rw [inter_eq_left.mpr (comp_sub hc)] at ht
    omega

lemma Rlsize (d : Data m) (i : Site m) (l : ℕ) :
    (Rl d i l).natAbs ≤ ∑ C ∈ defects i d,2*load d C := by
  let D := around i l
  let g := best D.edges d
  let S := (components (occ g)).filter fun C => componentValue D g C i ≠ 0
  have hs : S ⊆ defects i d := fun _ h =>
    active_defect (mem_filter.mp h).1 (mem_filter.mp h).2
  have he : Rl d i l = ∑ C ∈ S,componentValue D g C i := by
    symm
    apply sum_subset (filter_subset _ _)
    intro C hc hn
    by_contra hm
    exact hn (mem_filter.mpr ⟨hc,hm⟩)
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset (f:=fun C => 2*load d C) hs)
  refine le_trans (b:=∑ C ∈ S,(componentValue D g C i).natAbs) ?_ ?_
  · exact Int.natAbs_sum_le _ _
  · refine sum_le_sum fun c hc => ?_
    have ht : c ∈ components (occ g) := (mem_filter.mp hc).1
    have hf := flat_cluster (flat_best D d) (Subset.refl _) ht (covers_refl _ _)
    exact (component_bound hf (middle i l)).trans (local_cost ht (Subset.refl _))

lemma Rsize (d : Data m) (i : Site m) :
    (R d i).natAbs ≤ ∑ C ∈ defects i d,2*load d C := Rlsize d i m

end Debye.Lift
