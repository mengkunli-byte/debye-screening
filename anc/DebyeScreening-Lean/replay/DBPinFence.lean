import DBPinCompare
import DBGateCost
import Mathlib.Data.Nat.Dist

/-!
# Actual square pin traces, at unit *mesh* resolution
Their interiors are components after cutting the trace; this does
not assert a crossing theorem or a continuum separation assumption.
-/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid RealBox Pins

variable {m N r L h o : ℕ} {B : RealBox (Site m)} {b : Bool}
  {z : Cell} {D : Strip} {η : ℝ}

def meshRad (b : Bool) (N : ℕ) (z : Cell) (i : Site m) :=
  max (Nat.dist (rotate b (lattice i)).1 (z.1*N)) (Nat.dist (rotate b (lattice i)).2 (z.2*N))

def heart (m : ℕ) (b : Bool) (N : ℕ) (z : Cell) (h : ℕ) :=
  (univ : Finset (Site m)).filter fun i => meshRad b N z i < h

def fence (m : ℕ) (b : Bool) (N : ℕ) (z : Cell) (h : ℕ) :=
  (univ : Finset (Site m)).filter fun i => meshRad b N z i = h

def rimSites (m : ℕ) (b : Bool) (N : ℕ) (D : Strip) :=
  (univ : Finset (Site m)).filter fun i => D.rim (project b N i)

lemma cut_sites (B : RealBox (Site m)) (b : Bool) (N : ℕ) (D : Strip) :
    within B (rimSites m b N D) = cutBox B b N D := by
  simp [within,cutBox,rimSites]

lemma rim_dis (h : D.Apart F) (hr : 0 < D.r) :
    Disjoint (rimSites m b N D) (rimSites m b N F) := by
  refine disjoint_left.mpr ?_
  intro i hi hv
  simp only [rimSites,mem_filter] at hi hv
  exact rim_separate h hr _ hi.2 hv.2

lemma meshRad_step {i j : Site m} (h : Grid.step i j) :
    meshRad b N z i ≤ meshRad b N z j + 1 ∧ meshRad b N z j ≤ meshRad b N z i + 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := (grid_edge h).adj
  simp only at ha hb hc hd
  cases b <;> simp [meshRad,rotate,Nat.dist] <;> omega

lemma heart_cut (he : B.bonds ⊆ Grid.bonds m) (b : Bool) (N : ℕ) (z : Cell) (h : ℕ) :
    Isolates B (fence m b N z h)ᶜ (heart m b N z h) := by
  refine ⟨?_,disjoint_sdiff,?_,?_⟩
  · intro i hi
    simp only [heart,fence,mem_filter,mem_univ,mem_compl] at *
    omega
  all_goals
    intro e hp hi hj
    have hv := meshRad_step (b:=b) (N:=N) (z:=z) ((mem_bonds e).mp (he hp))
    simp only [heart,fence,mem_filter,mem_univ,mem_compl,mem_sdiff,true_and] at hi hj
    omega

lemma meshRad_point (hz : z ∈ unitZone (4*r)) (b : Bool) (N : ℕ) (hh : h ≤ r*N) :
    ∃ i : Site (side (4*r*N)),meshRad b N z i = h := by
  obtain ⟨⟨_,hx⟩,⟨_,hy⟩⟩ :
      (21*(4*r) ≤ z.1 ∧ z.1 < 28*(4*r)) ∧ 21*(4*r) ≤ z.2 ∧ z.2 < 28*(4*r) := by
    simpa [unitZone] using hz
  have hu := Nat.mul_le_mul_right N hx.le
  have hv := Nat.mul_le_mul_right N hy.le
  simp only [mul_assoc] at hu hv
  have ha : z.1*N+h < side (4*r*N) := by unfold side; rw [mul_assoc 4]; omega
  have hb : z.2*N < side (4*r*N) := by unfold side; rw [mul_assoc 4]; omega
  cases b
  · exact ⟨(⟨_,ha⟩,⟨_,hb⟩),by simp [meshRad,rotate,Nat.dist]⟩
  · exact ⟨(⟨_,hb⟩,⟨_,ha⟩),by simp [meshRad,rotate,Nat.dist]⟩

lemma fence_ne (hz : z ∈ unitZone (4*r)) (b : Bool) (N : ℕ) (hh : h ≤ r*N) :
    (fence (side (4*r*N)) b N z h).Nonempty := by
  obtain ⟨i,hi⟩ := meshRad_point hz b N hh
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

lemma heart_ne (hz : z ∈ unitZone (4*r)) (b : Bool) (N : ℕ) (hh : 0 < h) :
    (heart (side (4*r*N)) b N z h).Nonempty := by
  obtain ⟨i,hi⟩ := meshRad_point hz b N (Nat.zero_le _)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi.symm ▸ hh⟩⟩

end Debye.Cross
