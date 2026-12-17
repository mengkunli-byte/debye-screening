import DBProjected

/-! Actual positive-mass comparison boxes. We retain the same site type
at all scales and isolate unused vertices. Thus the Gibbs marginal on
the retained edges is the corresponding free box; no identification
of different configuration spaces is hidden in the bookkeeping. -/

open Finset MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid RealBox

variable {m s N : ℕ} {β z bK η K : ℝ} {b : Bool} {D F : Strip}

def Strip.rim (D : Strip) (x : Cell) : Prop :=
  |(x.1:ℝ)-D.x| ≤ (D.r:ℝ)/50 ∧ |(x.2:ℝ)-⌊D.center⌋| ≤ (D.r:ℝ)/50

def cutBox (B : RealBox (Site m)) (b : Bool) (N : ℕ) (D : Strip) : RealBox (Site m) :=
  {B with bonds := B.bonds.filter (fun e => D.rim (project b N e.1) ∧ D.rim (project b N e.2))}

def stripCells (m : ℕ) (b : Bool) (N : ℕ) (η : ℝ) (D : Strip) :=
  (univ.image (project (m:=m) b N)).filter (D.Inside η)

def gate (B : RealBox (Site m)) (b : Bool) (N : ℕ) (η : ℝ) (D : Strip) :
    Set (Mark (Site m)) :=
  {ω | ω.2 ⊆ B.bonds ∧ through b N η D ω.2}

lemma gate_meas (B : RealBox (Site m)) : MeasurableSet (gate B b N η D) :=
  (Set.to_countable {S | S ⊆ B.bonds ∧ through b N η D S}).measurableSet.preimage measurable_snd

lemma rim_separate (h : D.Apart F) (hd : 0 < D.r) (x : Cell) (hx : D.rim x) :
    ¬F.rim x := by
  intro hx'
  have hz := abs_sub_le (D.x:ℝ) x.1 F.x
  rw [abs_sub_comm (D.x:ℝ) x.1] at hz
  unfold Strip.Apart at h
  linarith [hx.1,hx'.1,Nat.cast_nonneg (α:=ℝ) F.r,
    show (0:ℝ)<D.r by exact_mod_cast hd]

lemma rim_core (hd : 100 ≤ D.r) {x : Cell} (hx : D.Inside η x) : D.rim x := by
  have hr : (100:ℝ) ≤ D.r := by exact_mod_cast hd
  refine ⟨by linarith [hx.1],?_⟩
  rw [abs_le]
  have hy := abs_le.mp hx.2.1
  constructor <;> linarith [Int.floor_le D.center,Int.lt_floor_add_one D.center]

lemma cut_warm (hd : 0 < β) (hs : 0 < s) (hN : 0 < N) :
    (cutBox (massive β z bK s N) b N D).Grounded := by
  apply RealBox.positive_mass (cutBox (massive β z bK s N) b N D) (warm hd hs hN (z:=z) (bK:=bK)).1
  intro i
  change 0 < heat s*(mesh N)^2 + 0
  have ht := heat_pos hs
  unfold mesh
  positivity

def stripTrial (β z bK : ℝ) (s N : ℕ) (b : Bool) (η : ℝ) (hd : 0 < β) (hs : 0 < s)
    (hN : 0 < N) (D : Strip) : Trial (Mark (Site (side (s*N)))) where
  μ := (cutBox (massive β z bK s N) b N D).marked
  finite := by
    have := (cutBox (massive β z bK s N) b N D).marked_prob (cut_warm hd hs hN)
    infer_instance
  cells := stripCells (side (s*N)) b N η D
  pair := hitsPair (cutBox (massive β z bK s N) b N D) b N
  event := gate (cutBox (massive β z bK s N) b N D) b N η D

lemma strip_cert {B : RealBox (Site m)} (hB : B.bonds ⊆ Grid.bonds m) (hN : 0 < N)
    {ω : Mark (Site m)} (h : ω ∈ gate B b N η D) :
    ∃ w n, Certifies (hitsPair B b N) (stripCells m b N η D) ω w n ∧ D.Crossed η w n := by
  rcases ω with ⟨v,S⟩
  obtain ⟨hS,w,l,hw,hd,hc⟩ := h
  refine ⟨fun i => project b N (w i),l,
    ⟨project_walk hN (Subset.trans hS hB) hw,?_,fun _ hi _ hj => hits B hS hw hi hj⟩,
      0,Nat.zero_le _,l,le_rfl,hd,?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_image.mpr ⟨w i,mem_univ _,rfl⟩,hc i hi⟩
  · intro i hi
    exact hc _ (by unfold Between at hi; omega)

end Debye.Cross
