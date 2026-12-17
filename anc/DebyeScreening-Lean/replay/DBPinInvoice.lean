import DBPinExpected
import DBPinBand
import DBZoneCost

/-!
# The positive comparison reduced to the actual insertion ledger

The random steps use arbitrary finite ordered nets, independently
permuted on the two sides. The contour option indices are taken from
nonempty initial finite intervals, also independently.
-/
open Finset MeasureTheory Filter
open scoped Classical
noncomputable section

namespace Debye.Pins
variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Data needed before taking either expectation over radii. In
particular, the cost on a pair of selected traces is a consequence,
not an input. -/
structure Invoice (P : Vessel ι) (acceptable : Finset ι → Finset ι → Prop) (K : ℝ) where
  r : ℕ
  s : ℕ
  b : ℕ
  n : ℕ
  m : ℕ
  A : ℝ
  R : ℝ
  C : ℝ
  U : Plan n (Fin (r+1)) ι b A R
  V : Plan m (Fin (s+1)) ι b A R
  I : Fin (r+1) → Finset ι
  O : Fin (s+1) → Finset ι
  L : Sample n (Fin (r+1)) → ℕ → Finset ι
  H : Sample m (Fin (s+1)) → ℕ → Finset ι
  book : BookE U V C (P.table L H)
  permit : ∀ i j,acceptable (I i) (O j)
  hI : ∀ y, (I y).Nonempty
  hO : ∀ z, (O z).Nonempty
  empty1 : ∀ w, L w 0 = ∅
  empty2 : ∀ w, H w 0 = ∅
  complete1 : ∀ w, I w.2 ⊆ L w (b+1)
  complete2 : ∀ w, O w.2 ⊆ H w (b+1)
  apart : ∀ w u, Disjoint (L w (b+1)) (H u (b+1))
  hA : 0 ≤ A
  hR : 0 < R
  hC : 0 ≤ C
  hb : (b:ℝ) ≤ R
  hb' : R ≤ ((b:ℝ)+1)^2
  budget : C+20*C*A^2 ≤ K

theorem Invoice.obtain_pair {P : Vessel ι} {D : Finset ι → Finset ι → Prop} {K : ℝ}
    (p : Invoice P D K) : ∃ I O,D I O ∧ P.logPair I O ≤ K := by
  obtain ⟨i,j,h⟩ := P.chooseE p.L p.H p.book p.I p.O p.hI p.hO p.empty1 p.empty2
    p.complete1 p.complete2 p.apart p.hA p.hR p.hC p.hb p.hb'
  exact ⟨_,_,p.permit i j,h.trans p.budget⟩

end Debye.Pins

namespace Debye.Cross
open Grid RealBox Pins

variable {m N r L : ℕ} {B : RealBox (Site m)} {b : Bool}
  {β z bK η t K C : ℝ}

def AdmissibleBand (m : ℕ) (b : Bool) (N : ℕ) (a : Cell) (D : Strip)
    (I O : Finset (Site m)) : Prop :=
  ∃ h o, Band D.r N h o ∧ I = fence m b N a h ∧ O = fence m b N a o

def StripInvoice (hb : Warm B) (b : Bool) (N : ℕ) (η : ℝ) (r L : ℕ) (C : ℝ) : Prop :=
  ∀ D : Strip,Eligible (unitZone (4*r)) η r L D →
    ∃ a ∈ unitZone (4*r),D.Inside η a ∧
      Nonempty (Invoice (Vessel.massive (within B (rimSites m b N D))
        (hb.within _).ground hb.pos) (AdmissibleBand m b N a D) C)

theorem StripInvoice.cost {hb : Warm B} (p : StripInvoice hb b N η r L C) :
    BandCost hb b N η r L C := by
  intro D hd
  obtain ⟨a,h₁,h₂,⟨v⟩⟩ := p D hd
  obtain ⟨_,_,⟨h,o,hb',rfl,rfl⟩,hh⟩ := v.obtain_pair
  exact ⟨a,h₁,h₂,h,o,hb',hh⟩

def StripCost (β z bK C : ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ L : ℕ,
    ∀ᶠ r in (atTop : Filter ℕ), ∀ᶠ N in (atTop : Filter ℕ), ∀ b : Bool,
      ∃ hb : Warm (massive β z bK (4*r) N), StripInvoice hb b N η r L C

theorem StripCost.compare (p : StripCost β z bK C) : PositiveCompare β z bK (Real.exp C) := by
  intro η hη L
  filter_upwards [p η hη L,eventually_ge_atTop (1000*2^L)] with r h hr
  filter_upwards [h,eventually_gt_atTop 0] with N h hN
  intro b
  obtain ⟨_,hp⟩ := h b
  exact hp.cost.compare (Subset.refl _) hN hr

theorem StripCost.decay {L₁ L₂ M A E : ℝ} (p : StripCost β z bK A)
    (w : Cordon.WallLimit β z bK t K E C)
    (hd : 0 < β) (hD : GridChi β z bK L₁)
    (hχ : Grid.NeutralChi β z bK L₂) (hL₂ : 0 ≤ L₂)
    (ha : Grid.AngleRisk β z bK) (hw : WeakMass β z bK)
    (hp : PotCompare β z bK M) (hM : 0 < M)
    (ht : 0 < t) (hk : 0 < K) (hl : 0 < E) (hC : 0 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ConnectionDecay β z bK ρ :=
  w.decay hd hD hχ hL₂ ha hw hp hM p.compare (Real.exp_pos _).le ht hk hl hC

end Debye.Cross
