import DBPressureGrowth
import DBPressureLocal
/-! # The thermodynamic one-mark coincidence

A local wall discrepancy bounded away from zero could be packed
quadratically. Integer change of scale and convexity turn this into
a quadratic discrepancy in the pressure, forbidden by the paired
boundary-noise argument. No differentiability of a limiting pressure
and no uniform control of the small-ball probability is required. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye
namespace Press.Atlas
open Marks Angular
variable {d z δ ε : ℝ} {q : Square} {w : Weight} (A : Atlas d)

lemma contradiction (hz : 0 < z) (hd : 0 < δ)
    (hl : ∀ (n : ℕ) (hn : 0 < n), δ*(n:ℝ)^2 ≤
      A.F .D (dilate q hn) z - A.F .N (dilate q hn) z) : False := by
  obtain ⟨K,hK⟩ := A.surface q hz (show 0 < δ/4 by positivity)
  obtain ⟨B,hB⟩ := A.area_bound q hz
  have hm (n : ℕ) (hn : 0 < n) : δ*(n:ℝ)^d ≤
      A.F .D q (ray d z n) - A.F .N q (ray d z n) := by
    have hR : (dilate q hn).radius = (n:ℝ)*q.radius := rfl
    have ht := hl n hn
    have hp : 0 < (n:ℝ) := by positivity
    rw [A.scale_F hn hR (b:=.D) (by decide),A.scale_F hn hR (b:=.N) (by decide),
      ←mul_sub] at ht
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^(2-d) by positivity)
    rw [mul_left_comm,ray_factor hp]
    exact ht
  obtain ⟨n,hn⟩ := exists_nat_gt
    (max 1 ((|K-A.G q z|+z*δ/2+3*z*B)/(z*δ/4)))
  have hn1 := (max_lt_iff.mp hn).1
  have hn0 : 0 < (n:ℝ) := by linarith only [hn1]
  have hn' : 0 < n := by exact_mod_cast hn0
  have hR : (dilate q hn').radius = (n:ℝ)*q.radius := rfl
  have hN := hB hR
  rw [A.scale_F hn' hR (b:=.N) (by decide)] at hN
  have hu : A.F .N q (ray d z n) ≤ B*(n:ℝ)^d := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^(2-d) by positivity)
    rw [mul_left_comm _ B,ray_factor hn0]
    exact hN
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 3*z*(n:ℝ)^(1-d) by positivity)
  rw [mul_mul_mul_comm (3*z) _ B,←Real.rpow_add hn0,sub_add_cancel,Real.rpow_one] at hu'
  have ht : A.G q (ray d z n) ≤ K+z*(δ/4)*(n:ℝ)^2 := hK n hn'
  have hlo := A.growth hz hd hm hn'
  have ht' := mul_lt_mul_of_pos_right
    ((div_lt_iff₀ (by positivity : 0 < z*δ/4)).mp (max_lt_iff.mp hn).2) hn0
  have hk' : K-A.G q z ≤ |K-A.G q z| * (n:ℝ) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hn1.le)
  linarith only [ht,ht',hlo,hu',hk']

lemma gap_below (hz : 0 < z) (hw : Positive w) (he : 0 < ε) :
    ∃ q : Square,(∀ x,x ∉ q.inside → w x = 0) ∧ A.gap q z w < ε := by
  by_contra! h
  obtain ⟨B,hB⟩ := w.bdd
  let C := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hc (x) : ‖w x‖ ≤ C := (hB x).trans (le_max_right _ _)
  obtain ⟨q,hq⟩ := (Square.eventual_cover w.compact).exists
  have hs : ∀ x,x ∉ q.inside → w x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hq h))
  exact A.contradiction (q:=q) hz (div_pos he hC) (fun n hn =>
    A.area_gap hz hw hc hC hs h (Q:=dilate q hn) rfl)

theorem gap_zero (hz : 0 < z) (hw : Positive w) :
    Tendsto (fun q => A.gap q z w) Square.exhaust (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨q,hs,hq⟩ := A.gap_below hz hw he
  filter_upwards [Outer.eventually q] with Q hQ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (A.gap_nonneg Q hw hz)]
  exact lt_of_le_of_lt (A.antitone hz hQ hw hs) hq

end Press.Atlas

theorem finiteFamily.single_gap {d z : ℝ} {ν : Family} {Z : Partitions}
    (h : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1) (hz : 0 < z)
    (w : Weight) (hw : Marks.Positive w) :
    Tendsto (fun q => (∫ a,Marks.single w a ∂ν .D q) - ∫ a,Marks.single w a ∂ν .N q)
      Square.exhaust (𝓝 0) := by
  obtain ⟨A⟩ := Press.atlas_of h hd hd1
  rw [(h.unique (A.ok z)).1]
  exact A.gap_zero hz hw

end Debye
#print axioms Debye.finiteFamily.single_gap
