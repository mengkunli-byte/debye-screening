import DBWindBox

/-! Local graph hypotheses for a reindexed connected vessel. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Pins
open RealBox
variable {ι ν κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ν] [Fintype ν] [Fintype κ]
  {A B : RealBox ι} {X : RealBox ν} {F : (ι → ℝ) → ℝ} {T V O U : Finset ν}

namespace Reindex
variable (e : ν ↪ ι)

structure Inside (B : RealBox ι) (X : RealBox ν) (V : Finset ν) : Prop extends Match e B X where
  mass : ∀ i ∈ V,B.mass (e i) = X.mass i
  room : ∀ a∈B.bonds,(a.1 ∈ V.map e → a.2 ∈ univ.map e) ∧
    (a.2 ∈ V.map e → a.1 ∈ univ.map e)

variable {e}
omit [Fintype ι] [DecidableEq ν] in
lemma Match.bond (h : Match e B X) {a : ν × ν} (ha : a ∈ X.bonds) :
    edges e a ∈ B.bonds := by
  have he : edges e a ∈ (within B (univ.map e)).bonds := by
    rw [h.edge]
    exact mem_map_of_mem _ ha
  exact (mem_filter.mp he).1

omit [Fintype ι] [DecidableEq ν] in
lemma Match.inverse (h : Match e B X) {a : ι × ι} (ha : a ∈ B.bonds)
    (hl : a.1 ∈ univ.map e) (hr : a.2 ∈ univ.map e) :
    ∃ b∈X.bonds,edges e b = a := by
  apply mem_map.mp
  rw [←h.edge]
  exact mem_filter.mpr ⟨ha,hl,hr⟩

lemma Inside.iso (h : Inside e B X V) (hs : Isolates X Oᶜ V) :
    Isolates B (O.map e)ᶜ (V.map e) := by
  refine ⟨?_,disjoint_sdiff,?_,?_⟩
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    exact mem_compl.mpr fun h => mem_compl.mp (hs.sub hj) (mem_map.mp h |>.elim fun a ha =>
      e.injective ha.2 ▸ ha.1)
  · intro a ha hl hr
    obtain ⟨b,hb,rfl⟩ := h.toMatch.inverse ha (map_subset_map.mpr (subset_univ V) hl)
      ((h.room a ha).1 hl)
    change e b.1 ∈ V.map e at hl
    change e b.2 ∈ (O.map e)ᶜ \ V.map e at hr
    apply hs.split.no b hb
    · simpa using hl
    · simpa using hr
  intro a ha hl hr
  obtain ⟨b,hb,rfl⟩ := h.toMatch.inverse ha ((h.room a ha).2 hl)
    (map_subset_map.mpr (subset_univ V) hl)
  change e b.2 ∈ V.map e at hl
  change e b.1 ∈ (O.map e)ᶜ \ V.map e at hr
  apply hs.split.rev b hb
  · simpa using hl
  · simpa using hr

variable {Q : Quilt ι κ} {f : κ → ν ↪ ι}
omit [Fintype ι] [Fintype κ] [DecidableEq ν] in
lemma ties {p : ν} (hm : ∀ i,Match (f i) B X)
    (hd : ∀ i,Q.D i = univ.map (f i)) (hp : ∀ i,Q.p i=f i p)
    (hu : ∀ E : Set ν,E.Nonempty → (∀ a∈X.bonds,a.1∈E ↔ a.2∈E) → p ∈ E) :
    Q.ties B := by
  intro i E he hb
  rw [hd i] at he hb
  rw [hp i]
  obtain ⟨x,hx,hE⟩ := he
  obtain ⟨j,_,rfl⟩ := mem_map.mp hx
  exact hu (f i ⁻¹' E) ⟨_,hE⟩ (fun a ha =>
    hb _ ((hm i).bond ha) (mem_map_of_mem _ (mem_univ _)) (mem_map_of_mem _ (mem_univ _)))

def unionMap (f : κ → ν ↪ ι) (O : Finset ν) :=
  univ.biUnion (fun i => O.map (f i))

omit [Fintype ι] [DecidableEq ν] in
lemma separate (hs : ∀ i,Q.D i = univ.map (f i)) {i : κ} (hv : Disjoint O V) :
    Disjoint (unionMap f O) (V.map (f i)) := by
  refine disjoint_left.mpr ?_
  intro x hx hh
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
  have he : j = i := Q.uniq (hs j ▸ map_subset_map.mpr (subset_univ O) hj)
    (hs i ▸ map_subset_map.mpr (subset_univ V) hh)
  subst j
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hh
  exact disjoint_left.mp hv (by simpa using hj) hy

lemma islands (h : ∀ i,Inside (f i) B X V) (hs : Isolates X Oᶜ V)
    (hd : ∀ i,Q.D i = univ.map (f i)) :
    Islands B (unionMap f O)ᶜ univ (fun i => V.map (f i)) := by
  constructor
  · intro i _
    apply ((h i).iso hs).trim
    · exact fun _ hv => mem_compl.mpr (disjoint_right.mp
        (separate hd (show Disjoint O V from disjoint_right.mpr
          (fun _ hh => mem_compl.mp (hs.sub hh)))) hv)
    exact compl_subset_compl.mpr fun _ hv => mem_biUnion.mpr ⟨_,mem_univ i,hv⟩
  intro i _ j _ hij
  exact Disjoint.mono (by rw [hd]; exact map_subset_map.mpr (subset_univ _))
    (by rw [hd]; exact map_subset_map.mpr (subset_univ _)) (Q.apart i j hij)

end Reindex
end Debye.Pins
