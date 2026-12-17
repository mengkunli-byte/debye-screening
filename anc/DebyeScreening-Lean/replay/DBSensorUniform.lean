import DBHarmonicCov
import DBOnUniform

/-! Uniform normalized constant mode for every (not necessarily odd)
sensor side n. The UV estimate treats coincident sites as well. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid
open Onsager
variable {d z bK d' : ℝ} {n : ℕ} {s t : Finset (Site n)}

def tileCost (d bK q z : ℝ) :=
  expBound (1 * (1:ℝ)^2 * (Real.exp (bK/2)*Shell.baseCost d 1 (Shell.margin d))
    * (rowCost q+1)^(d/q)) (d/q) z

lemma unit_scale (hn : 0 < n) : n * mesh n = 1 := by
  unfold mesh
  exact mul_inv_cancel₀ (by positivity)

lemma micro_amplitude (hn : 0 < n) (bK d : ℝ) :
    amplitude d bK (mesh n) = Real.exp (bK/2) * Real.exp (d * Real.log n) := by
  have hp : 0 < mesh n := by unfold mesh; positivity
  rw [amplitude, Real.rpow_def_of_pos hp, mesh, Real.log_inv,neg_mul_neg,mul_comm _ d]

lemma micro_activity (hn : 0 < n) (hd : 0 < z) (bK d : ℝ) :
    0 < act d z bK (mesh n) := by
  rw [act,micro_amplitude hn]
  unfold mesh
  positivity

lemma unit_cube_bound {q : ℝ} (hd : 0 < d) (hdq : d < q) (hq : q < 1)
    (hz : 0 < z) (bK : ℝ) (hn : 0 < n) :
    (box n d (act d z bK (mesh n)) 0 .D).Z / (box n d 0 0 .D).Z ≤ tileCost d bK q z := by
  have hq0 := hd.trans hdq
  let H := Real.exp (bK/2)*Shell.baseCost d 1 (Shell.margin d)
  have hh : 0 ≤ H := by unfold H Shell.baseCost; positivity
  let Q : Square := ⟨0,1,zero_lt_one⟩
  let w := Q.window
  have hw (y : Plane) : ‖w y‖ ≤ 1 := by
    by_cases h : y ∈ Q.inside <;> simp [w, Square.window,h]
  have ha : 0 < mesh n := by unfold mesh; positivity
  have he := unit_scale hn
  have h1 : IsProbabilityMeasure (box n d 0 0 .D).law :=
    (real_law n d 0 0 .D hd le_rfl (Or.inl rfl)).2.1
  have hm := sample_measurable (n:=n) 0 (mesh n) d bK
  have h2 := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 h1
  have hb := moments_bound (mesh_rows hq0.le hq hn) ha (area_site ha.le he.le)
    zero_le_one (sq_nonneg _) hh (div_nonneg hd.le hq0.le) ((div_lt_one hq0).mpr hdq).le
    (Shell.bare_D 0 bK hd hq0 ha zero_lt_one he.ge) w hw
  have hz' := hb.exp (by have := rowCost_pos hq; positivity) ((div_lt_one hq0).mpr hdq) hz
  have hr (i : Site n) (y) (hy : y ∈ cell 0 (mesh n) i) : w y = 1 := by
    have hi : y ∈ Q.inside := by
      change ‖y-0‖ < 1
      apply (cell_near _ ha _ hy).trans_lt
      linarith
    simp [w, Square.window, hi]
  let B := box n d (act d z bK (mesh n)) 0 .D
  have hm' : Measurable (fun x : Sample => Real.exp (z * ‖x.2 w‖)) :=
    (measurable_const.mul (absoluteMark_meas w)).exp
  refine le_trans ?_ hz'.2
  change B.Z / B.bare.Z ≤ _
  rw [←RealBox.Z_ratio,integral_map hm.aemeasurable hm'.aestronglyMeasurable]
  refine integral_mono (B.tilt_integrable (grounded n _ _ _ _ hd le_rfl (Or.inl rfl)))
    ((integrable_map_measure hm'.aestronglyMeasurable hm.aemeasurable).mp hz'.1) ?_
  intro x
  change Real.exp ((box n d (coupling z d bK (mesh n)) 0 .D).phaseSum x) ≤
    Real.exp (z*‖mark 0 (mesh n) d bK x w‖)
  rw [tilt_phase 0 ha d bK z 0 .D w hr,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hz.le

def unitThreshold (d d' bK z : ℝ) :=
  max 0 (max ((Real.log 8192 - Real.log z) - bK/2)
    ((20000*d + 6400 / stiffness d') + 50000 / stiffness d))

lemma unit_amp_lower (hn : 0 < n) (hz : 0 < z) (ht : n^2 ≤ 4096*t.card) :
    Real.exp (d * Real.log n - unitThreshold d d' bK z) ≤
       ((t.card:ℝ) * act d z bK (mesh n))/2 := by
  have hp : 0 < (n:ℝ) := by positivity
  have ht' : (n:ℝ)^2 ≤ 4096 * t.card := by exact_mod_cast ht
  have h : (Real.log 8192 - Real.log z) - bK/2 ≤ unitThreshold d d' bK z :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  apply le_trans (Real.exp_le_exp.mpr (sub_le_sub_left h _))
  rw [show d*Real.log n - (Real.log 8192 - Real.log z - bK/2)
        = bK/2 + (d*Real.log n) + Real.log z - Real.log 8192 by ring,
      Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hz,Real.exp_log (by norm_num : (0:ℝ)<8192),
      act,micro_amplitude hn,mesh]
  field_simp
  nlinarith only [ht']

def reading (t : Finset (Site n)) (A : ℝ) := ((t.card:ℝ) * A) • weights t

lemma reading_eq {i : Site n} (A : ℝ) :
    reading t A i = if i ∈ t then A else 0 := by
  by_cases hi : i ∈ t
  · have hp : 0 < t.card := card_pos.mpr ⟨i,hi⟩
    simp only [reading,Pi.smul_apply,smul_eq_mul,weights,hi,ite_true]
    field_simp
  · simp [reading,weights,hi]

lemma reading_valid (t : Finset (Site n)) {A : ℝ} (ha : 0 ≤ A) :
    0 ≤ reading t A ∧ ∀ i, reading t A i ≤ A := by
  constructor <;> intro i <;> rw [reading_eq] <;> split <;> simp [ha]

def readD (d d' bK z q : ℝ) :=
  max (tileCost d bK q z) (2 * unitThreshold d d' bK z + 1)

theorem unit_control (p : Site n) (hs : s.Nonempty) (hd : 0 < d) (hd' : 0 < d')
    (hz : 0 < z) {q : ℝ} (hdq : d < q) (hq : q < 1)
    (hs' : n^2 ≤ 2*s.card) (hv : Visible s t) (ht : n^2 ≤ 4096*t.card)
    (bK : ℝ) :
    Sensor.Controlled (Sensor.harmonic (Order.geom (patchCov p hs hd hd'))
      (reading t (act d z bK (mesh n)))) (readD d d' bK z q) := by
  have hn : 0 < n := Nat.zero_lt_of_lt p.1.isLt
  have hk : 0 < stiffness d := by unfold stiffness; positivity
  have hk' : 0 < stiffness d' := by unfold stiffness; positivity
  have hu : t.Nonempty := card_pos.mp (by nlinarith only [ht,show 0 < n^2 by positivity])
  have ht0 : 0 ≤ unitThreshold d d' bK z := le_max_left _ _
  have ht' : 20000*d + 6400/stiffness d' + 50000/stiffness d ≤ unitThreshold d d' bK z :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hD : 2 * unitThreshold d d' bK z + 1 ≤ readD d d' bK z q := le_max_right _ _
  have hG := patch_law p hs hd hd'
  have hμ := Order.geom_prob (patchCov p hs hd hd')
  have ha := reading_valid t (micro_activity hn hz bK d).le
  refine ⟨by linarith, ?_,?_⟩
  · let B := box n d (act d z bK (mesh n)) 0 .D
    have hb : B.Grounded := grounded n _ _ _ _ hd le_rfl (Or.inl rfl)
    refine (Sensor.bound_above hG ha.1 B hb ha.2 ?_ 0).trans ?_
    · intro f
      rw [patch_var]
      exact le_add_of_nonneg_right (RealBox.dualVar_nonneg _ (anchored p d' hd') _)
    · exact (unit_cube_bound hd hdq hq hz bK hn).trans
        ((show tileCost d bK q z ≤ readD d d' bK z q from le_max_left _ _).trans (by linarith [Real.add_one_le_exp (readD d d' bK z q)]))
  · intro k
    have hu1 : 0 < 50000 / stiffness d := by positivity
    have hu2 : 0 < 20000*d := by positivity
    exact le_trans (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hD (sq_nonneg _))))
      (Sensor.gaussian_envelope hG (weights t) (weights_mass hu) (weights_nonneg t)
        ht0 (unit_amp_lower hn hz ht) ((patch_diag p hs hd hd' hs' hv hu).trans
          (add_le_add_right (by linarith) _))
        ((patch_average p hs hd hd' hn hs' hv ht).trans (by linarith)) k)

end Debye.Grid

