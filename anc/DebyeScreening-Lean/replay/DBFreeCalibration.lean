import DBPeriodicCore
import DBNeutralTile

/-!
# A comparison-box test assessed on the quotient

The long-path test uses the representative selected by the *whole*
comparison-box mean. Outside two calibration errors this is identical
to the representative chosen by the *local* cell mean. The other
errors only cost susceptibility on zero-sum vectors.
-/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Debye.Cross
open RealBox

variable {d n R : ℕ} (B : RealBox (Grid.Site d)) {o x : Cell}
    {T C : ℝ} {E : Finset (Grid.Site d)}

def principalLift (E : Finset (Grid.Site d)) (T : ℝ) (v : Grid.Heights d) :
    Grid.Heights d := fun i => v i - 8*T*(wind T (mean E v):ℝ)

lemma principalLift_meas : Measurable (principalLift E T) := by
  refine Measurable.of_eval fun i => (measurable_pi_apply i).sub ?_
  exact ((measurable_of_countable (fun k : ℤ => (k:ℝ))).comp
    ((wind_meas T).comp (mean_meas E))).const_mul _

def raw (o : Cell) (R : ℕ) (x : Cell) (v : Grid.Heights d) :=
  Bond.eval (B.edgeProb v) (bondWindow B o R x)
    (fun S => if LocalLong o R x S then 1 else 0)

lemma raw_meas : Measurable (raw B o R x) :=
  Bond.eval_meas (Q:=fun v => B.edgeProb v)
    (f:=fun _ s => if LocalLong o R x s then 1 else 0)
    (fun e => (B.edgeProb_cont e).measurable) (fun _ => measurable_const) _

lemma raw_bounds (h : B.Grounded) (v : Grid.Heights d) :
    0 ≤ raw B o R x v ∧ raw B o R x v ≤ 1 := by
  apply Bond.eval_bounds (B.edgeProb_bounds h v)
  intro s; split <;> norm_num

def compass (T : ℝ) (E : Finset (Grid.Site d)) :=
  {v : Grid.Heights d | T/2 < |principal T (mean E v)|}

lemma compass_meas : MeasurableSet (compass T E) :=
  measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((principal_meas T).comp (mean_meas E)))

def ringAt (x : Cell) (n : ℕ) := near x ∩ square n

lemma ring_in {y : Cell} (hy : y ∈ ringAt x n) : Adj x y ∧ y ∈ square n := by
  obtain ⟨ht,hh⟩ := mem_inter.mp hy
  simp only [near,mem_product,mem_Icc] at ht
  exact ⟨by unfold Adj; omega,hh⟩

lemma wind_near (hT : 0 < T) {a b : ℝ} (hb : |principal T b| ≤ T/2)
    (ha : |a-b| ≤ T/2) :
    wind T a = wind T b ∧ |principal T a| ≤ T := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  obtain ⟨h₃,h₄⟩ := abs_le.mp ha
  have hh : |a-8*T*(wind T b:ℝ)| ≤ T := by
    unfold principal at h₁ h₂
    exact abs_le.mpr (by constructor <;> linarith)
  have he := wind_shift hT (a-8*T*(wind T b:ℝ)) (wind T b)
  rw [sub_add_cancel,wind_small hT hh,zero_add] at he
  exact ⟨he,by unfold principal; rw [he]; exact hh⟩

lemma raw_agrees (hT : 0 < T) (ht : Tile n (R^2) (gridTiles d o R))
    (hx : x ∈ square n) {v : Grid.Heights d} (hv : v ∉ compass T E)
    (h : ∀ y ∈ ringAt x n, |mean (gridTiles d o R y) v-mean E v| ≤ T/2) :
    watch B o R n (gridTiles d o R) (R^2) T x v = raw B o R x (principalLift E T v) := by
  have hs y (hy : y ∈ ringAt x n) :
      |avg (gridTiles d o R) (R^2) v y - mean E v| ≤ T/2 := by
    have hm := h y hy
    unfold mean at hm
    rw [ht.size y (ring_in hy).2] at hm
    exact hm
  have hx' := hs x (mem_inter.mpr ⟨mem_near (around x),hx⟩)
  have ha := wind_near hT (not_lt.mp hv) hx'
  have he : ¬Offset n T (avg (gridTiles d o R) (R^2) v) x := by
    rintro (h₁|⟨y,hy,ha',hd⟩)
    · exact not_lt.mpr ha.2 h₁
    have h₁ := hs y (mem_inter.mpr ⟨mem_near ha'.adj,hy⟩)
    exact not_lt.mpr ((abs_sub_le _ (mean E v) _).trans
      (by rw [abs_sub_comm (mean E v)]; linarith)) hd
  have hg : liftAt (gridTiles d o R) (R^2) T x v = principalLift E T v := by
    ext i
    rw [liftAt,principalLift,ha.1]
  rw [watch,ite_eq_right he,hg]
  rfl

lemma raw_cost (hg : B.Grounded) (hT : 0 < T) (ht : Tile n (R^2) (gridTiles d o R))
    (hx : x ∈ square n) (v : Grid.Heights d) :
    watch B o R n (gridTiles d o R) (R^2) T x v ≤
      raw B o R x (principalLift E T v) + (compass T E).indicator (1 : Grid.Heights d → ℝ) v +
        (∑ y ∈ ringAt x n, (mean (gridTiles d o R y) v-mean E v)^2)/(T/2)^2 := by
  have h0 := (watch_range (o:=o) (J:=gridTiles d o R) (n:=n) (L:=R^2)
    (T:=T) (R:=R) (x:=x) B hg v).2
  have h1 := (raw_bounds (o:=o) (x:=x) (R:=R) B hg (principalLift E T v)).1
  by_cases hm : v ∈ compass T E
  · rw [Set.indicator_of_mem hm,Pi.one_apply]
    exact h0.trans ((le_add_of_nonneg_left h1).trans (le_add_of_nonneg_right (by positivity)))
  rw [Set.indicator_of_notMem hm,add_zero]
  by_cases hu : ∀ y ∈ ringAt x n, |mean (gridTiles d o R y) v-mean E v| ≤ T/2
  · rw [raw_agrees B hT ht hx hm hu]
    exact le_add_of_nonneg_right (by positivity)
  push Not at hu
  obtain ⟨y,hy,hh⟩ := hu
  refine h0.trans ((le_trans ?_ (le_add_of_nonneg_left h1)))
  rw [le_div_iff₀ (by positivity),one_mul]
  apply le_trans _ (single_le_sum (f:=fun i => (mean (gridTiles d o R i) v-mean E v)^2)
    (fun _ _ => sq_nonneg _) hy)
  exact sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < T/2)]; exact hh.le)

end Debye.Cross
