import DBRatioInsert
import DBRatioFirstPair
/-! The first mixed increment on a vessel does not use a nonempty
prior. In the massless case the one common period is charged exactly once. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Trail
open Slits Pins
variable {n N R a h i j : ℕ} {c y x : Site n} 
  {d M Z V bK t A : ℝ} {H U : Finset (Site n)}
  {P : Vessel (Site n)} {D : RealBox (Site n)}


variable (X : Trail c N R 0 (8*R*N)) (Y : Trail c N R (4*R*N) (11*R*N))
    (w v : Token R)


def start := X.g.pool.eye (w.1 ⟨0,X.g.pool.large⟩)

lemma start_near : rangeOf c (X.start w) ≤ 12*(R*N) := by
  have h := (X.g.range (w.1 ⟨0,X.g.pool.large⟩)).2
  unfold start;omega

lemma setup (h : Config N d bK M Z t A) (hm : Room c N R) :
    Setup (X.track w 1) (X.start w) N 6 d bK M Z t A := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hm.side X.large (X.start_near w)
  refine ⟨h.pos,h.small,h.unit,h.mass,h.mass_cap,h.act,h.strength,h.act_cap,
    h₁,h₂,h₃,h₄,?_,?_⟩
  · rw [X.first]
    exact fun i hi => (X.g.sites _ i hi).1
  · refine ⟨∅,{(X.start w).2.val},by simp,?_⟩
    rw [X.first]
    exact fun i hi=>.inr (mem_singleton.mpr (congrArg Fin.val (X.g.sites _ i hi).2))

lemma start_far : ∀ y∈Y.track v 1,4*N < rangeOf (X.start w) y :=
  fun _ hy=> X.far Y w v (.inl ⟨_,rfl⟩) hy

lemma start_inc (P : Vessel (Site n)) :
    inc (P.table X.track Y.track (w,v)) 0 0 = P.logPair (X.track w 1) (Y.track v 1) := by
  simp only [inc,Vessel.table,Vessel.logPair,X.zero,Y.zero,union_empty,empty_union,
    Vessel.amount_zero,Nat.zero_add]

theorem start_free (h : Config N d bK M Z 0 A) (hm : Room c N R) (p : Site n) :
    inc ((Cross.periodBox p h.pos h.act).table X.track Y.track (w,v)) 0 0 ≤
       firstPrice (Slits.budget d bK M Z 6) (liftExpense d) := by
  rw [X.start_inc]
  exact (X.setup w h hm).period p (X.ne w (by decide)) (Y.ne v (by decide)) (X.start_far Y w v)

theorem start_mass (h : Config N d bK M Z t A) (hm : Room c N R)
    (hg : D.Grounded) (ha : ∀ i,0 ≤ D.activity i)
    (ho : Focus D (box n d A t .N) (region c (13*R*N))) (hχ : Trace D ∅ c N R V) :
    inc ((Vessel.massive D hg ha).table X.track Y.track (w,v)) 0 0 ≤
       firstPrice (Slits.budget d bK M Z 6) (energyPrice d V) := by
  rw [X.start_inc]
  have hs := small_sub X.large (X.start_near w)
  have hh := hχ _ hs (hm.small_card X.large h.unit (X.start_near w))
  simp only [no_history,wipe,notMem_empty,ite_false] at hh
  exact (X.setup w h hm).massive hg ha (ho.mono hs) hh
    (X.ne w (by decide)) (Y.ne v (by decide)) (X.start_far Y w v)

end Debye.Grid.Trail

