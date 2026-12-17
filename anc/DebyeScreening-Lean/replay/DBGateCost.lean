import DBGate

/-! Separated strips use a common constant for different radii.
The field comparison is only applied to ordinary bounded local probes,
not to marks, paths or connectivity probabilities. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical
namespace Debye.Cross
open RealBox Grid

variable {m N r L : ℕ} {b : Bool} {η β z bK C K : ℝ}
  {B : RealBox (Site m)}

structure RealCore (b : Bool) (N : ℕ) (η : ℝ) (D : Strip) (f : Heights m → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ v, 0 ≤ f v ∧ f v ≤ 1
  fixed : ∀ v w, (∀ i, D.Inside η (project b N i) → v i = w i) → f v = f w

def CompareRoom (B : RealBox (Site m)) (b : Bool) (N : ℕ) (η : ℝ)
    (r L : ℕ) (C : ℝ) : Prop :=
  ∀ (S : Finset Position) (U : Position → Strip),
    (∀ u ∈ S, Eligible (unitZone (4*r)) η r L (U u)) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (U u).Apart (U v)) →
    ∀ f : Position → Heights m → ℝ,
      (∀ u ∈ S, RealCore b N η (U u) (f u)) →
      (∫ v, ∏ u ∈ S, f u v ∂B.law) ≤
        ∏ u ∈ S, C*(∫ v, f u v ∂(cutBox B b N (U u)).law)

theorem CompareRoom.gates (h : CompareRoom B b N η r L C)
    (hB : B.Grounded) (he : B.bonds = Grid.bonds m)
    (hD : ∀ D, (cutBox B b N D).Grounded)
    (hr : 100*2^L ≤ r) (S : Finset Position) (U : Position → Strip)
    (hu : ∀ u ∈ S, Eligible (unitZone (4*r)) η r L (U u))
    (hs : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (U u).Apart (U v)) :
    B.marked.real (⋂ u ∈ S, stripEvent m b N η (U u)) ≤
      ∏ u ∈ S, C*(cutBox B b N (U u)).marked.real
        (gate (cutBox B b N (U u)) b N η (U u)) := by
  have hz (u) (h : u ∈ S) : 100 ≤ (U u).r :=
    le_trans ((Nat.le_div_iff_mul_le (by positivity : 0 < 2^L)).mpr hr) (hu u h).1
  have hj u (hu : u ∈ S) v (hv : v ∈ S) (a : u ≠ v) :=
    band_disjoint (b:=b) (N:=N) (η:=η) B (hs u hu v hv a) (hz u hu) (hz v hv)
  have hg (D : Strip) : stripEvent m b N η D = gate B b N η D := by
    unfold gate stripEvent
    rw [he]
  simp_rw [hg]
  rw [gates_integral B hB S U hj]
  refine le_trans (h S U hu hs (fun u => unmark B b N η (U u))
    (fun _ _ => ⟨unmark_meas _,unmark_range _ hB,fun _ _ h => unmark_local _ h⟩)) ?_
  apply le_of_eq
  refine prod_congr rfl fun i hi => ?_
  rw [gate_integral _ (hD _),unmark_cut B (hz i hi)]

def PositiveCompare (β z bK C : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ L : ℕ,
    ∀ᶠ r in (atTop : Filter ℕ), ∀ᶠ N in (atTop : Filter ℕ), ∀ b : Bool,
      CompareRoom (massive β z bK (4*r) N) b N η r L C

def PairLimit (β z bK K : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ L : ℕ,
    ∀ᶠ r in (atTop : Filter ℕ), ∀ᶠ N in (atTop : Filter ℕ), ∀ b : Bool,
      Pairs (massive β z bK (4*r) N) b N (unitZone (4*r)) K ∧
      ∀ D, Eligible (unitZone (4*r)) η r L D →
         Pairs (cutBox (massive β z bK (4*r) N) b N D) b N
           (stripCells (side (4*r*N)) b N η D) K

theorem PositiveCompare.thin (hp : PositiveCompare β z bK C)
    (ha : PairLimit β z bK K) (hd : 0 < β) : ThinLimit β z bK K C := by
  intro η hη L
  filter_upwards [hp η hη L,ha η hη L,eventually_ge_atTop (100*2^L),
    eventually_gt_atTop 0] with r hP hA hr hr'
  filter_upwards [hP,hA,eventually_gt_atTop 0] with N hP' hA' hN
  intro b
  exact ⟨(hA' b).1,(hA' b).2,(hP' b).gates (warm hd (by positivity) hN)
    rfl (fun _ => cut_warm hd (by positivity) hN) hr⟩

end Debye.Cross
