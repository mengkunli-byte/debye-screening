import DBPressureSurface
/-! A persistent local gap would fill up a whole square of tiles. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye.Press
open Grid Energy Marks Angular
variable {d z ε B : ℝ} {q Q : Square} {r : ℕ} {w : Weight}

def dominated (q : Square) (B : ℝ) (w : Weight) : Weight where
  toFun := fun x => (B:ℂ)*q.window x - w x
  bdd := by
    obtain ⟨D,hD⟩ := w.bdd
    obtain ⟨C,hC⟩ := q.window.bdd
    refine ⟨|B| * C + D,fun x => (norm_sub_le _ _).trans <| add_le_add ?_ (hD x)⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
  meas := (measurable_const.mul q.window.meas).sub w.meas
  compact := (q.window.compact.mul_left (f:=fun _ => (B:ℂ))).sub w.compact

lemma dominated_pos (hw : Positive w) (hB : ∀ x,‖w x‖ ≤ B)
    (hs : ∀ x,x ∉ q.inside → w x = 0) : Positive (dominated q B w) := by
  intro x
  by_cases hx : x ∈ q.inside
  · have hh := hB x
    rw [wt_norm hw] at hh
    simpa [dominated,Square.window,hx,(hw x).1] using hh
  · simp [dominated,Square.window,hx,hs x hx]

namespace Atlas
variable (A : Atlas d)

lemma cover_gap (hz : 0 < z) (hw : Positive w) (hB : ∀ x,‖w x‖ ≤ B)
    (hs : ∀ x,x ∉ q.inside → w x = 0) (Q : Square) :
    A.gap Q z w ≤ B * A.gap Q z q.window := by
  have h (b : Wall) : first (A.M z b Q) (dominated q B w) =
      B*first (A.M z b Q) q.window - first (A.M z b Q) w := by
    simpa [Fin.sum_univ_two,sub_eq_add_neg] using first_linear
      (A.ok z b Q) A.hd A.hd1 (dominated q B w) ![B,-1] ![q.window,w]
      (ae_of_all _ fun y => by simp [dominated,Fin.sum_univ_two,sub_eq_add_neg])
  have hh := A.gap_nonneg Q (dominated_pos hw hB hs) hz
  rw [gap,h,h] at hh
  unfold gap
  linarith only [hh]

lemma local_gap (hz : 0 < z) (hw : Positive w) (hB : ∀ x,‖w x‖ ≤ B)
    (hs : ∀ x,x ∉ q.inside → w x = 0)
    (hl : ∀ S : Square,(∀ x,x ∉ S.inside → w x = 0) → ε ≤ A.gap S z w)
    {T : Square} (hT : T.radius = q.radius) (ho : Outer T Q) :
    ε ≤ B * A.gap Q z T.window := by
  let S : Square := ⟨q.center+(Q.center-T.center),Q.radius,Q.pos⟩
  have hS : Outer q S := by
    simp only [Outer,S,sub_add_cancel_left,norm_neg]
    rw [norm_sub_rev]
    exact hT ▸ ho
  let v := pull T.center q.center 1 one_pos w
  have hv : Positive v := fun _ => hw _
  have hv' : ∀ x,x ∉ T.inside → v x = 0 := by
    intro x hx
    apply hs
    exact mt (zoom_inside (q:=T) (Q:=q) one_pos (by simp [hT]) x).mp hx
  have e (b : Wall) (hb : b ≠ .P) : first (A.M z b S) w = first (A.M z b Q) v := by
    rw [A.translate (Q:=S) (q:=Q) rfl hb]
    congr 1
    apply weight_ext
    funext x
    simp only [v,pull,zoom,S,one_smul]
    congr 1
    abel
  apply (hl S fun x hx => hs x (fun h => hx (hS.inside h))).trans
  rw [gap,e .D (by decide),e .N (by decide)]
  exact A.cover_gap hz hv (fun _ => hB _) hv' Q

lemma tile_mean (Q : Square) (hr : Q.radius = (r:ℝ)*q.radius) (z : ℝ) (b : Wall) :
    A.F b Q z = ∑ i : Site r, first (A.M z b Q) (tile q Q i).window := by
  have e (i : Site r) : piece (tile q Q i) Q.window = (tile q Q i).window := by
    apply weight_ext
    funext x
    by_cases h : x ∈ (tile q Q i).inside
    · simp [piece,Square.window,h,(tile_out hr i).inside h]
    · simp [piece,Square.window,h]
  simpa only [F,one_mul] using first_linear (A.ok z b Q) A.hd A.hd1 Q.window
    (fun _ : Site r => 1) (fun i => (tile q Q i).window) (by
      simpa only [e,Complex.ofReal_one,one_mul] using assemble hr Q.window)

lemma area_gap (hz : 0 < z) (hw : Positive w) (hB : ∀ x,‖w x‖ ≤ B) (hb : 0 < B)
    (hs : ∀ x,x ∉ q.inside → w x = 0)
    (hl : ∀ S : Square,(∀ x,x ∉ S.inside → w x = 0) → ε ≤ A.gap S z w)
    (hr : Q.radius = (r:ℝ)*q.radius) :
    (ε / B) * (r:ℝ)^2 ≤ A.F .D Q z - A.F .N Q z := by
  have h (i : Site r) : ε/B ≤ A.gap Q z (tile q Q i).window :=
    (div_le_iff₀ hb).mpr ((A.local_gap hz hw hB hs hl (T:=tile q Q i) rfl (tile_out hr i)).trans_eq (mul_comm _ _))
  rw [A.tile_mean Q hr,A.tile_mean Q hr,←sum_sub_distrib]
  apply le_trans _ (sum_le_sum (s:=univ) fun i _ => h i)
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp [Site,sq,mul_comm]

end Atlas
end Debye.Press
