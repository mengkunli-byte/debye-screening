import DBWarm
import DBCrossingLimit

/-! Unit-cell projection of an actual walk. Both coordinate orderings
are included so horizontal arguments alone suffice. Subsegments use
only edges of the given walk, never nearest-neighbour shortcuts. -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid RealBox

variable {m N l : ℕ} {S : Finset (Site m × Site m)} {w : ℕ → Site m}
    {x y : Cell} {b : Bool} {D : Strip} {η K : ℝ}

def rotate (b : Bool) (x : Cell) : Cell := if b then (x.2,x.1) else x

def project (b : Bool) (N : ℕ) (i : Site m) :=
  rotate b (cellAt (0,0) N (lattice i))

def projectFlag (b : Bool) (N : ℕ) (x : Cell) (i : Site m) : ℝ :=
  if project b N i = x then 1 else 0

def hitsPair (B : RealBox (Site m)) (b : Bool) (N : ℕ) (x y : Cell) : Set (Mark (Site m)) :=
  B.reach (projectFlag b N x) (projectFlag b N y)

def through (b : Bool) (N : ℕ) (η : ℝ) (D : Strip)
    (S : Finset (Site m × Site m)) : Prop :=
  ∃ w : ℕ → Site m, ∃ l : ℕ, Chain S w l ∧
    (D.r:ℝ)/2000 ≤ dist (project b N (w 0)) (project b N (w l)) ∧
      ∀ i ≤ l, D.Inside η (project b N (w i))

def stripEvent (m : ℕ) (b : Bool) (N : ℕ) (η : ℝ) (D : Strip) : Set (Mark (Site m)) :=
  {ω | ω.2 ⊆ Grid.bonds m ∧ through b N η D ω.2}

lemma through_meas : MeasurableSet (stripEvent m b N η D) :=
  (Set.to_countable {S | S ⊆ Grid.bonds m ∧ through b N η D S}).measurableSet.preimage measurable_snd

lemma hitsPair_meas (B : RealBox (Site m)) :
    MeasurableSet (hitsPair B b N x y) := B.reach_meas _ _

lemma hits (B : RealBox (Site m)) (hs : S ⊆ B.bonds) (hw : Chain S w l)
    {v : Heights m} {i j : ℕ} (hi : i ≤ l) (hj : j ≤ l) :
    (v,S) ∈ hitsPair B b N (project b N (w i)) (project b N (w j)) := by
  refine ⟨hs,?_⟩
  rintro ⟨I,hI,ha,hb⟩
  have hp : I (w i) := by
    by_contra hn
    simpa [projectFlag] using ha _ hn
  have hn : ¬I (w j) := by
    intro h
    simpa [projectFlag] using hb _ h
  have h₀ (u) (hu : u ≤ l) : I (w 0) ↔ I (w u) := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rcases hw u hu with he|he
      · exact (ih (by omega)).trans (hI _ he)
      · exact (ih (by omega)).trans (hI _ he).symm
  exact hn ((h₀ _ hj).mp ((h₀ _ hi).mpr hp))

lemma project_walk (hN : 0 < N) (hs : S ⊆ Grid.bonds m) (hw : Chain S w l) :
    Walk (fun i => project b N (w i)) l := by
  intro i hi
  have he := (chain_walk hs hw i hi).coarse_step hN (0,0)
  have ha : Adj (cellAt (0,0) N (lattice (w i))) (cellAt (0,0) N (lattice (w (i+1)))) := by
    rcases he with he|he
    · rw [he]; exact around _
    · exact he.adj
  obtain ⟨ha,hb,hc,hd⟩ := ha
  cases b
  · exact ⟨ha,hb,hc,hd⟩
  · exact ⟨hc,hd,ha,hb⟩

lemma lifts_strip (hw : Chain S w l)
    (hc : D.Crossed η (fun i => project b N (w i)) l) :
    through b N η D S := by
  obtain ⟨i,hi,j,hj,hd,hc⟩ := hc
  let u := min i j
  let v := max i j
  have huv : u ≤ v := by unfold u v; omega
  refine ⟨fun t => w (u+t),v-u,hw.crop huv (by unfold v; omega),?_,?_⟩
  · dsimp only
    rw [Nat.add_zero,Nat.add_sub_of_le huv]
    rcases le_total i j with h|h
    · simpa [u,v,min_eq_left h,max_eq_right h] using hd
    · rw [dist_rev]
      simpa [u,v,min_eq_right h,max_eq_left h] using hd
  · intro k hk
    exact hc _ (by change u ≤ u+k ∧ u+k ≤ v; omega)

lemma actual_path (B : RealBox (Site m)) (he : B.bonds = Grid.bonds m)
    (hN : 0 < N) (hs : S ⊆ B.bonds) (hw : Chain S w l) {v : Heights m} {E : Finset Cell}
    (hp : ∀ i ≤ l, project b N (w i) ∈ E) :
    PathOver (hitsPair B b N) E (stripEvent m b N η) η (v,S)
      (fun i => project b N (w i)) l := by
  have hs' : S ⊆ Grid.bonds m := he ▸ hs
  refine ⟨⟨project_walk hN hs' hw,hp,fun _ hi _ hj => hits B hs hw hi hj⟩,?_⟩
  exact fun _ h => ⟨hs', lifts_strip hw h⟩

def Pairs (B : RealBox (Site m)) (b : Bool) (N : ℕ) (E : Finset Cell) (K : ℝ) : Prop :=
  ∀ I ⊆ E, ∑ x ∈ I, ∑ y ∈ I,
    B.probConnect (projectFlag b N x) (projectFlag b N y) ≤ K * I.card

lemma Pairs.pair_control {B : RealBox (Site m)} {E : Finset Cell}
    (h : Pairs B b N E K) (hB : B.Grounded) (hK : 0 ≤ K) :
    PairControl B.marked (hitsPair B b N) E K := by
  refine ⟨hK,fun _ _ _ _ => hitsPair_meas B,?_⟩
  intro I hI
  simp only [hitsPair,B.marked_connection _ _ hB]
  exact h I hI

end Debye.Cross
