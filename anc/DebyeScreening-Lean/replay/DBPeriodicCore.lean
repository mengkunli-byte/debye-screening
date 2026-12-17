import DBTileGrid

/-! Locality and common periodic invariance under a collar shift.
No invariance under independent site shifts is asserted. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Debye.Cross
open RealBox

variable {d n R : ℕ} (B : RealBox (Grid.Site d)) {o x : Cell} {T : ℝ}

def core (d : ℕ) (o : Cell) (R : ℕ) (x : Cell) := by
  classical
  exact (univ : Finset (Grid.Site d)).filter fun i => collar o R x (lattice i)

structure PeriodicCore (o : Cell) (R : ℕ) (T : ℝ) (x : Cell)
    (f : Grid.Heights d → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ v, 0 ≤ f v ∧ f v ≤ 1
  local_shift : ∀ v w (k : ℤ), (∀ i ∈ core d o R x, w i = v i + 8*T*k) → f w = f v

lemma around (u : Cell) : Adj u u := by unfold Adj; omega

lemma avg_local {u : Cell} {v w : Grid.Heights d}
    (ha : Adj x u) (hw : ∀ i ∈ core d o R x, w i = v i) :
    avg (gridTiles d o R) (R^2) w u = avg (gridTiles d o R) (R^2) v u := by
  unfold avg
  rw [sum_congr rfl fun i hi => hw i (mem_filter.mpr ⟨mem_univ _,tile_in hi ha⟩)]

lemma bond_local {ι : Type*} {q r : ι → ℝ} {G : Finset ι}
    (h : ∀ e ∈ G, q e = r e) (f : Finset ι → ℝ) :
    Bond.eval q G f = Bond.eval r G f := by
  apply sum_congr rfl
  intro s hs
  unfold Bond.mass
  rw [prod_congr rfl fun e he => h e (mem_powerset.mp hs he)]
  congr 2
  exact prod_congr rfl fun e he => congrArg (fun t => 1-t) (h e (mem_sdiff.mp he).1)

lemma eval_local {v w : Grid.Heights d}
    (hw : ∀ i ∈ core d o R x, w i = v i)
    (f : Finset (Grid.Site d × Grid.Site d) → ℝ) :
    Bond.eval (B.edgeProb w) (bondWindow B o R x) f =
    Bond.eval (B.edgeProb v) (bondWindow B o R x) f := by
  have hq e (he : e ∈ bondWindow B o R x) : B.edgeProb w e = B.edgeProb v e := by
    have hc := (mem_filter.mp he).2
    rw [edgeProb,edgeProb,shutLog,shutLog,hw _ (mem_filter.mpr ⟨mem_univ _,hc.1⟩),
      hw _ (mem_filter.mpr ⟨mem_univ _,hc.2⟩)]
  exact bond_local hq f

lemma watch_local {v w : Grid.Heights d}
    (hw : ∀ i ∈ core d o R x, w i = v i) :
    watch B o R n (gridTiles d o R) (R^2) T x w =
    watch B o R n (gridTiles d o R) (R^2) T x v := by
  have hm := avg_local (around x) hw
  have hoff : Offset n T (avg (gridTiles d o R) (R^2) w) x ↔
      Offset n T (avg (gridTiles d o R) (R^2) v) x := by
    unfold Offset
    rw [hm]
    refine or_congr Iff.rfl (exists_congr fun y => and_congr_right fun _ =>
      and_congr_right fun hy => ?_)
    rw [avg_local hy.adj hw]
  unfold watch
  simp only [hoff]
  split
  · rfl
  apply eval_local
  intro i hi
  rw [liftAt,liftAt,hm,hw i hi]

theorem watch_core (h : B.Grounded) (hT : 0 < T)
    (ht : Tile n (R^2) (gridTiles d o R)) (hx : x ∈ square n) :
    PeriodicCore o R T x (watch B o R n (gridTiles d o R) (R^2) T x) := by
  refine ⟨watch_meas B,watch_range B h,?_⟩
  intro v w k hw
  exact (watch_local B hw).trans (watch_shift B hT ht hx v k)

end Debye.Cross
