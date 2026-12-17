import DBRatioFirst
import DBRatioAnchorFloor

/-! First patch: no history, no susceptibility asserted for a periodic
vessel. All quantities are tested in lattice units. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins RealBox Shell
open scoped Classical
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}

variable {p : Site n} {I : Finset (Site n)}


variable {bK M Z V : ℝ} {ℓ : ℕ} {Y : Finset (Site n)}

lemma no_history (B : RealBox (Site n)) : ground B ∅ = B := by
  simp [ground,extra]

structure Setup (X : Finset (Site n)) (c : Site n) (N ℓ : ℕ)
    (d bK M Z t A : ℝ) : Prop where
  pos : 0 < d
  small : d < 1
  unit : 0 < N
  mass : 0 ≤ t
  mass_cap : t*(N:ℝ)^2 ≤ M
  act : 0 ≤ A
  strength : 0 ≤ Z
  act_cap : A*(N:ℝ)^2 ≤ Z * amplitude d bK (N:ℝ)⁻¹
  xl : 5*N ≤ c.1.val
  xr : c.1.val+5*N < n
  yl : 5*N ≤ c.2.val
  yr : c.2.val+5*N < n
  pins : ∀ i∈X,rangeOf c i ≤ N
  lines : ∃ L T : Finset ℕ,L.card + T.card ≤ ℓ ∧ ∀ i∈X,i.1.val∈L ∨ i.2.val∈T

namespace Setup
variable (u : Setup X c N ℓ d bK M Z t A)
include u

lemma block : ∃ P : SquareBlock n (2*(4*N)+1), RingBox P c (4*N) N := by
  have h₁ := u.xl
  have h₂ := u.xr
  have h₃ := u.yl
  have h₄ := u.yr
  have h₅ := u.unit
  let P : SquareBlock n (2*(4*N)+1) :=
    ⟨(c.1.val-4*N,c.2.val-4*N), by dsimp;omega,by dsimp;omega⟩
  refine ⟨P,by dsimp [P];omega,by dsimp [P];omega,rfl,u.unit,by omega,le_rfl,?_⟩
  intro i hi
  rw [P.inside] at hi
  dsimp [P] at hi
  unfold groundedEnds
  split_ifs <;> omega

lemma levels (hp : RingBox P c R N) : Data d bK M Z N t A m :=
  ⟨u.pos,u.small,by exact_mod_cast u.unit,by
    have h : N ≤ m := by rw [hp.width];have := hp.small; omega
    exact_mod_cast h,
    by exact_mod_cast hp.diameter,u.mass,u.mass_cap,u.act,u.strength,u.act_cap⟩

lemma cover (P : SquareBlock n m) :
    ∃ L : Finset (Fin m), L.card ≤ ℓ ∧ Covers P L ∅ (P.points\X) := by
  obtain ⟨L,T,ht,hl⟩ := u.lines
  let pull (a : ℕ) (U : Finset ℕ) : Finset (Fin m) :=
    univ.filter (fun i => a+i.val ∈ U)
  have card (a : ℕ) (U : Finset ℕ) : (pull a U).card ≤ U.card :=
    card_le_card_of_injOn (fun i : Fin m => a+i.val)
      (fun i hi => (mem_filter.mp hi).2)
      (fun _ _ _ _ he => Fin.ext (Nat.add_left_cancel he))
  refine ⟨pull P.lo.1 L ∪ pull P.lo.2 T,
    (card_union_le _ _).trans ((Nat.add_le_add (card _ _) (card _ _)).trans ht),?_⟩
  intro i hi
  have hm : P.put i ∈ P.points := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hx : P.put i ∈ X := by
    apply Classical.byContradiction
    intro hn
    exact hi.elim (fun h => h (mem_sdiff.mpr ⟨hm,hn⟩)) (notMem_empty _)
  rcases hl _ hx with hx|hy
  · exact Or.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,hx⟩)))
  · exact Or.inr (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hy⟩)))

lemma inside (hp : RingBox P c R N) : X ⊆ P.points :=
  fun _ hi => hp.mem.mpr ((u.pins _ hi).trans (by have := hp.small;omega))

omit u in
lemma apart (hp : RingBox P c R N) (hFar : ∀ i∈Y,4*N < rangeOf c i) :
    Disjoint P.points Y :=
  disjoint_left.mpr fun i hi hy => (hFar i hy).not_ge ((hp.mem.mp hi).trans hp.large)

lemma phases (hp : RingBox P c R N) (h : Admits (box n d A t b) P.points) :
    PhaseWindow (rim P.points N) (budget d bK M Z ℓ) (rate d bK M Z ℓ)
       (oldZ (box n d A t b) P.points) ∧
    PhaseWindow (rim P.points N) (budget d bK M Z ℓ) (rate d bK M Z ℓ)
       (newZ (box n d A t b) P.points X) := by
  obtain ⟨L,hL,hs⟩ := u.cover P
  have h₀ : Admits (ground (box n d A t b) ∅) P.points := by rwa [no_history]
  have he (x) : extension (box n d A t b) P.points (wipe P.points x) =
      extension (box n d A t b) P.points x :=
    ext_eq h fun i hi => by simp [wipe,hi]
  constructor
  · have hh := (u.levels hp).phase (old_covers hs) hL h₀ Subset.rfl hp.inner
    simp only [no_history,he] at hh
    exact hh
  · have hh := (u.levels hp).phase hs hL (h₀.mono sdiff_subset) sdiff_subset
      (fun i hi => hp.inner i (sdiff_subset hi))
    rw [no_history] at hh
    exact hh

end Setup
end Debye.Slits
