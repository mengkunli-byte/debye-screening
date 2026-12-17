import DBPinWindow
import DBPinSites
import DBRatioTerrace

/-! A concrete pair of plans at one scale, with the radii already
calibrated to the two cuts in both boundary comparisons. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Trail
open Pins Cross Slits
variable {n N R a h : ℕ} {c : Site n} {D F : ℝ}
    {P : Vessel (Site n)}

abbrev Inner (c : Site n) (N R : ℕ) := Trail c N R 0 (8*R*N)
abbrev Outer (c : Site n) (N R : ℕ) := Trail c N R (4*R*N) (11*R*N)

theorem build (hs : SitesSafe c N R) (hN : 0<N) (hR : 10000≤R) :
    Nonempty (Inner c N R) ∧ Nonempty (Outer c N R) := by
  obtain ⟨_,hx,_,hy⟩ := hs
  rw [mul_assoc 13] at hx hy
  obtain ⟨G⟩ := Garden.exist (a:=0) c hN hR (by omega) (by omega)
  obtain ⟨T⟩ := Garden.exist (a:=4*R*N) c hN hR (by rw [mul_assoc 4];omega) (by omega)
  obtain ⟨U⟩ := RingCover.exist c hN R (8*R*N)
  obtain ⟨V⟩ := RingCover.exist c hN R (11*R*N)
  exact ⟨⟨G,U,hR⟩,⟨T,V,hR⟩⟩

lemma room_of_safe (hs : SitesSafe c N R) : Room c N R :=
  ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2⟩

lemma ring_ne (T : Trail c N R a h) (hs : SitesSafe c N R)
    (hh : h ≤ 11*R*N) (j : Fin R) : (T.ring j).Nonempty := by
  let t := h+j.val*N
  have hi := hs.2.1
  have hx := Nat.mul_le_mul_right N j.isLt.le
  rw [mul_assoc 11] at hh
  rw [mul_assoc 13] at hi
  let x : Site n := (⟨c.1.val+t,by unfold t;omega⟩,c.2)
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,by simp [rangeOf,x,t,Nat.dist]⟩⟩

def plan (T : Trail c N R a h) (hD : 0≤D) :=
  T.g.toPlan T.q T.thick T.large hD

def billed (D F : ℝ) := F + 20*F*(10000*D)^2

lemma billed_nonneg (D : ℝ) (hF : 0 ≤ F) : 0 ≤ billed D F := by unfold billed;positivity

theorem send (X : Inner c N R) (Y : Outer c N R) (hs : SitesSafe c N R)
    {Ok : Finset (Site n) → Finset (Site n) → Prop}
    (ho : ∀ j k,Ok (traceAt c N R 8 j) (traceAt c N R 11 k))
    (hD : 0≤D) (hF : 0≤F)
    (book : BookE (X.plan hD) (Y.plan hD) F (P.table X.track Y.track)) :
    Nonempty (Invoice P Ok (billed D F)) := by
  have hR := X.large
  cases R with
  | zero => omega
  | succ r =>
    have hb : r+1 ≤ ((r+1).sqrt+1)^2 := by
      simpa only [sq] using (Nat.lt_succ_sqrt (r+1)).le
    refine ⟨⟨r,r,_,_,_,_,_,_,X.plan hD,Y.plan hD,X.ring,Y.ring,X.track,Y.track,
      book,ho,X.ring_ne hs ?_,Y.ring_ne hs le_rfl,X.zero,Y.zero,X.complete,Y.complete,
      (fun w u => X.apart Y w u _ _),by positivity,by positivity,hF,?_,?_,le_rfl⟩⟩
    · exact Nat.mul_le_mul_right N (Nat.mul_le_mul_right _ (by norm_num : 8≤11))
    · exact_mod_cast Nat.sqrt_le_self (r+1)
    · exact_mod_cast hb

def pack (X : Inner c N R) (Y : Outer c N R) (hD : 0≤D)
    (Z : Finset (Site n) → History (Site n))
    (hχ : ∀ i ≤ R.sqrt, ∀ j ≤ R.sqrt, Av
      (fun w => (Z (X.old Y i j w)).meanSquare) (fun _ => total F R i j))
    (hs : ∀ w v : Token R, inc (P.table X.track Y.track (w,v)) 0 0 ≤ F)
    (hit : ∀ i ≤ R.sqrt,∀ j ≤ R.sqrt,0 < i+j → ∀ w v : Token R,
      inc (P.table X.track Y.track (w,v)) i j ≤
        tally ((X.plan hD).patch i w) ((Y.plan hD).patch j v) (Z (X.old Y i j (w,v))).kernel) :
    BookE (X.plan hD) (Y.plan hD) F (P.table X.track Y.track) where
  past i j w := Z (X.old Y i j w)
  visible i hi j hj w v hw hv := congrArg Z (X.old_seen Y hi hj w v hw hv)
  susceptibility i hi j hj := by
    have ht := hχ i hi j hj
    unfold Av at ht
    rw [sum_const,card_univ,nsmul_eq_mul] at ht
    exact ht
  firstPair w := hs w.1 w.2
  insert i hi j hj h w := hit i hi j hj h w.1 w.2

theorem total_inc {K : ℝ} {i j : ℕ} (h : K≤F) :
    total K R i j ≤ total F R i j :=
  mul_le_mul_of_nonneg_right h (by positivity)

end Debye.Grid.Trail
