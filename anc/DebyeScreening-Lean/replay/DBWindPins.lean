import DBWindBasic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins.Winding
open RealBox

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] {I J S : Finset ι}
  {A B : RealBox ι} (W : Winding ι κ S)

lemma series_integral {α β : Type} [MeasurableSpace α] {μ : Measure α} [Countable β]
    {F : β → α → ℝ} {g : α → ℝ} {s : ℝ}
    (hn : ∀ i x,0 ≤ F i x)
    (hf : ∀ i,Integrable (F i) μ)
    (hg : ∀ x, HasSum (fun i => F i x) (g x))
    (hs : HasSum (fun i => ∫ x,F i x ∂μ) s) :
    (∫ x,g x ∂μ) = s := by
  have hh : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hn _ _)]
    exact hs.summable
  rw [← show (fun x => ∑' i, F i x) = g from funext fun x => (hg x).tsum_eq,
    ← integral_tsum_of_summable_integral_norm hf hh]
  exact hs.tsum_eq

lemma release (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (hd : Disjoint (I ∪ J) S) (he : Disjoint I J) (y : ι → ℝ) :
    Integrable (fun v => W.mass B I (y + put J v)) ∧
    (∫ v,W.mass B I (y + put J v)) = W.mass B (I ∪ J) y := by
  let F := fun k v => fibre B I (y + W.offset k + put J v)
  have H k := (admits_all h _).release ha he (y+W.offset k)
  have hs : HasSum (fun k => ∫ v,F k v) (W.mass B (I ∪ J) y) := by
    simp only [F,(H _).2]
    exact W.series h ha hd y
  have ht v : HasSum (fun k => F k v) (W.mass B I (y + put J v)) := by
    simpa only [F,add_right_comm y (put J v)] using
      W.series h ha (disjoint_of_subset_left subset_union_left hd) (y+put J v)
  have H' := series_integral (F:=F)
    (fun k v => ((admits_all h _).pos ha _).le) (fun k => (H k).1) ht hs
  refine ⟨?_,H'⟩
  by_contra hn
  rw [integral_undef hn] at H'
  exact (W.pos h ha hd y).ne H'

lemma release_zero (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (hd : Disjoint (I ∪ J) S) (he : Disjoint I J) :
    Integrable (fun v => W.mass B I (put J v)) ∧
    (∫ v,W.mass B I (put J v)) = W.mass B (I ∪ J) 0 := by
  simpa only [zero_add] using W.release h ha hd he 0

lemma pin_ratio (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (hd : Disjoint (I ∪ J) S) (he : Disjoint I J) (y : ι → ℝ) :
    W.mass B I y * W.mass B (I ∪ J) 0 ≤ W.mass B (I ∪ J) y * W.mass B I 0 := by
  have hc := B.proper h ha (W.shape_inj (disjoint_of_subset_left subset_union_left hd))
  have H := (B.aligned ha).pin (Aligned.along (W.shape I)) y 0 (volume : Measure (J → ℝ))
    (put J).toAddMonoidHom (replica_mix κ I)
    (Aligned.along_meas _) hc.fiber_int
    (by simpa only [W.aligned_mass,LinearMap.toAddMonoidHom_coe] using (W.release h ha hd he y).1)
    (by simpa only [W.aligned_mass,LinearMap.toAddMonoidHom_coe] using (W.release_zero h ha hd he).1)
  simp only [W.aligned_mass,LinearMap.toAddMonoidHom_coe] at H
  rw [← (W.release_zero h ha hd he).2,← (W.release h ha hd he y).2]
  exact H

end Debye.Pins.Winding

