import DBPinMask

/-! Nested traces.  The outer trace must disconnect the inside in
the *original* graph, not merely in the cut box. -/
open Finset MeasureTheory
noncomputable section
namespace Debye.Pins
open RealBox

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] {B : RealBox ι}
  {T D V H O W : Finset ι}

structure Collar (B : RealBox ι) (T D V H O W : Finset ι) : Prop where
  observed : T.Nonempty
  first : H.Nonempty
  second : O.Nonempty
  inside : T ⊆ V
  room : V ⊆ D
  outer : O ⊆ D
  screen : Screen (within B D) T H O W
  cut : Isolates B Oᶜ V

lemma Collar.sub (h : Collar B T D V H O W) : T ⊆ D := h.inside.trans h.room

lemma Collar.cut_local (h : Collar B T D V H O W) : Isolates (within B D) Oᶜ V :=
  ⟨h.cut.sub,h.cut.split.dis,
    fun e he => h.cut.split.no e (mem_filter.mp he).1,
    fun e he => h.cut.split.rev e (mem_filter.mp he).1⟩

lemma Collar.same (h : Collar B T D V H O W) : SameOn B (within B D) V := by
  apply same_cut _ _ h.room
  intro e he
  constructor
  · intro hu
    by_contra hn
    exact h.cut.split.no e he hu
      (mem_sdiff.mpr ⟨mem_compl.mpr fun h' => hn (h.outer h'),fun h' => hn (h.room h')⟩)
  · intro hv
    by_contra hn
    exact h.cut.split.rev e he hv
      (mem_sdiff.mpr ⟨mem_compl.mpr fun h' => hn (h.outer h'),fun h' => hn (h.room h')⟩)

def Warm.rate (h : Warm B) (D H O : Finset ι) :=
  (Vessel.massive (Pins.within B D) (h.within D).ground h.pos).logPair H O

theorem Collar.pay (h : Collar B T D V H O W) (hb : Warm B) {C : ℝ}
    (hc : hb.rate D H O ≤ C) :
    rat B V T ≤ Real.exp C * rat (within B D) D T := by
  have hg := (hb.within D).ground
  rw [h.same.rat_eq, ← h.cut_local.rat_eq (admits_all hg _) hb.pos h.inside,
    ← (isolates_within B D).rat_eq (admits_all hg _) hb.pos h.sub]
  exact Vessel.massive_guard hg hb.pos h.screen h.observed h.first hc

section Family

variable {U : Finset κ} {T D V H O W : κ → Finset ι}

theorem collar_islands (h : ∀ i ∈ U,Collar B (T i) (D i) (V i) (H i) (O i) (W i))
    (hp : ∀ i ∈ U,∀ j ∈ U,i ≠ j → Disjoint (D i) (D j)) :
    Islands B (U.biUnion O)ᶜ U V := by
  refine ⟨?_,fun i hi j hj hn => Disjoint.mono (h i hi).room (h j hj).room (hp i hi j hj hn)⟩
  intro i hi
  apply (h i hi).cut.trim _ (compl_subset_compl.mpr (subset_biUnion_of_mem O hi))
  intro x hx
  apply mem_compl.mpr
  intro hx'
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hx'
  by_cases q : i = j
  · subst j
    exact mem_compl.mp ((h i hi).cut.sub hx) hv
  exact disjoint_left.mp (hp i hi j hj q) ((h i hi).room hx) ((h j hj).outer hv)

theorem collar_cost (hb : Warm B)
    (h : ∀ i ∈ U,Collar B (T i) (D i) (V i) (H i) (O i) (W i))
    (hp : ∀ i ∈ U,∀ j ∈ U,i ≠ j → Disjoint (D i) (D j))
    {C : κ → ℝ} (hc : ∀ i ∈ U,hb.rate (D i) (H i) (O i) ≤ C i) :
    rat B univ (U.biUnion T) ≤ (∏ i ∈ U,Real.exp (C i)) *
      rat (tiles B U D) univ (U.biUnion T) := by
  have hu := collar_islands h hp
  have ha (i) (hi : i ∈ U) := (h i hi).inside
  have ht (i) (hi : i ∈ U) := (h i hi).sub
  have he : U.biUnion T ⊆ (U.biUnion O)ᶜ :=
    biUnion_subset.mpr fun i hi => (ha i hi).trans (hu.iso i hi).sub
  apply ((admits_all hb.ground univ).rat_mono hb.pos he (subset_univ _)).trans
  have hg := hb.tiles U D
  rw [hu.rat_prod ha (admits_all hb.ground _) hb.pos,
    (islands_tiles B hp).rat_prod ht (admits_all hg.ground _) hg.pos,←prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => ((admits_all hb.ground _).rat_pos hb.pos _).le) ?_
  intro i hi
  rw [(same_tile B hp i hi).rat_eq]
  exact (h i hi).pay hb (hc i hi)

end Family
end Debye.Pins
