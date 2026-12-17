import DBPinRim

/-!
# From one selected real pair per scale to the product bound
This reduction needs no uniformity in the number of selected strips.
-/
open Finset MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid RealBox Pins

variable {m N r h o L : ℕ} {B : RealBox (Site m)} {b : Bool}
  {z : Cell} {D : Strip} {η C : ℝ}

def Band (k N h o : ℕ) : Prop := k*N ≤ 125*h ∧ h < o ∧ 70*o ≤ k*N

theorem strip_collar {B : RealBox (Site (side (4*r*N)))} (hB : B.bonds ⊆ Grid.bonds _)
    (hN : 0 < N) (hr : 1000 ≤ D.r) (hu : D.r ≤ r)
    (hz : z ∈ unitZone (4*r)) (hz' : D.Inside η z)
    (hb : Band D.r N h o) :
    Collar B (heart _ b N z h) (rimSites _ b N D) (heart _ b N z o)
      (fence _ b N z h) (fence _ b N z o) (heart _ b N z h) := by
  obtain ⟨hi,hh,ho⟩ := hb
  have h₁ : o ≤ r*N := by have := Nat.mul_le_mul_right N hu;omega
  have h₂ : 0 < h := by
    have : 0 < D.r*N := by positivity
    omega
  refine ⟨heart_ne hz b N h₂,fence_ne hz b N (hh.le.trans h₁),fence_ne hz b N h₁,
    fun i he => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp he).2 hh⟩,
    fun i he => heart_in_rim hr hN ho hz' (mem_filter.mp he).2.le,
    fun i he => heart_in_rim hr hN ho hz' (mem_filter.mp he).2.le,?_,heart_cut hB _ _ _ _⟩
  refine ⟨Subset.refl _,?_,disjoint_left.mpr ?_,heart_cut (Subset.trans (filter_subset _ _) hB) _ _ _ _⟩
  · intro i he
    exact mem_compl.mpr fun hh' => (lt_trans (mem_filter.mp he).2 hh).ne (mem_filter.mp hh').2
  · intro i h₃ h₄
    exact hh.ne ((mem_filter.mp h₃).2.symm.trans (mem_filter.mp h₄).2)

def BandCost (hb : Warm B) (b : Bool) (N : ℕ) (η : ℝ) (r L : ℕ) (C : ℝ) : Prop :=
  ∀ D : Strip,Eligible (unitZone (4*r)) η r L D →
  ∃ z ∈ unitZone (4*r),D.Inside η z ∧ ∃ h o : ℕ,Band D.r N h o ∧
    hb.rate (rimSites _ b N D) (fence _ b N z h) (fence _ b N z o) ≤ C

theorem BandCost.compare {B : RealBox (Site (side (4*r*N)))} {hb : Warm B}
    (ha : BandCost hb b N η r L C)
    (he : B.bonds ⊆ Grid.bonds _) (hN : 0 < N) (hr : 1000*2^L ≤ r) :
    CompareRoom B b N η r L (Real.exp C) := by
  intro S U hu hp F hf
  have hh (i) (hi : i ∈ S) := ha (U i) (hu i hi)
  choose! z hz hz' h o h₁ h₂ using hh
  have hl (i) (hi : i ∈ S) : 1000 ≤ (U i).r :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 2^L) |>.mpr hr).trans (hu i hi).1
  have hc := fun i hi => strip_collar (b:=b) he hN (hl i hi) (hu i hi).2.1
    (hz i hi) (hz' i hi) (h₁ i hi)
  have hd (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hij : i ≠ j) :=
    rim_dis (m:=side (4*r*N)) (b:=b) (N:=N) (hp _ hi _ hj hij)
      (lt_of_lt_of_le (by norm_num) (hl i hi))
  have ht (i) (hi : i ∈ S) : TestOn (F i) (heart _ b N (z i) (h i)) := by
    obtain ⟨hf,hb',hm⟩ := hf i hi
    exact ⟨hf,fun x => (hb' x).1,fun x => (hb' x).2,
      fun x y hu => hm x y (fun u he => hu u (core_heart (hl i hi) hN (h₁ i hi).1 (hz' i hi) he))⟩
  simpa only [cut_sites] using
    collar_compare (T:=fun i => heart _ b N (z i) (h i))
      (D:=fun i => rimSites _ b N (U i)) (V:=fun i => heart _ b N (z i) (o i))
      (H:=fun i => fence _ b N (z i) (h i)) (O:=fun i => fence _ b N (z i) (o i))
      (W:=fun i => heart _ b N (z i) (h i)) (C:=fun _ => C) hb hc hd h₂ F ht

end Debye.Cross
