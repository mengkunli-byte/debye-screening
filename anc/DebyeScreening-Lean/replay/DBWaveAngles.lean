import DBPavement
import DBLiftRound
import DBLiftMGF
import DBLiftRisk
import DBWavePredict

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Finset MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory ENNReal
noncomputable section
namespace Debye.Grid
open Recovery (atPhase)
variable {n m k L : ℕ} {d σ ε:ℝ}

lemma atPhase_zero : atPhase 0=1 := by simp [atPhase]

lemma atPhase_mul_arg (z:ℂ) : (‖z‖:ℂ)*atPhase z.arg = z := Complex.norm_mul_exp_arg_mul_I z

lemma atPhase_arg (t:ℝ) : atPhase (atPhase t).arg = atPhase t := by
  simpa [atPhase_norm] using atPhase_mul_arg (atPhase t)

lemma atPhase_eq {s t:ℝ} (h:atPhase s = atPhase t) :
    ∃n:ℤ,s=t+2*Real.pi*n := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨n,?_⟩
  have hu := congrArg Complex.im hn
  simp at hu; linarith

lemma atPhase_period (t:ℝ) (n:ℤ) : atPhase (t+2*Real.pi*n) = atPhase t := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  exact ⟨n,by push_cast; ring⟩

lemma angle_chord_aux (t:ℝ) (ht:|t|≤Real.pi) :
    2*|t| ≤ Real.pi * ‖atPhase t - 1‖ := by
  have hf := Real.mul_le_sin (x:=|t|/2) (by positivity) (by linarith)
  have hs : Real.sin (|t|/2) ≤ |Real.sin (t/2)| := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]; exact le_abs_self _
    · rw [abs_of_nonpos h,neg_div,Real.sin_neg]; exact neg_le_abs _
  have he : ‖atPhase t-1‖=2*|Real.sin (t/2)| := by
    rw [atPhase,mul_comm,Complex.norm_exp_I_mul_ofReal_sub_one]; simp
  have hk := mul_le_mul_of_nonneg_left (hf.trans hs) Real.pi_pos.le
  rw [he]
  field_simp at hk
  linarith

def lag (z:ℂ) (t:ℝ) := (atPhase (z.arg-t)).arg
lemma lag_bound (z:ℂ) (t:ℝ) : |lag z t|≤Real.pi := Complex.abs_arg_le_pi _

lemma lag_price (z:ℂ) (t:ℝ) : |lag z t|≤Real.pi*‖z-atPhase t‖ := by
  have hd := angle_chord_aux _ (lag_bound z t)
  have hx : ‖atPhase (lag z t) -1‖ = ‖atPhase z.arg-atPhase t‖ := by
    rw [lag,atPhase_arg,←one_mul ‖atPhase (z.arg-t)-1‖, ←atPhase_norm t,
      ←norm_mul,mul_sub,mul_one,←atPhase_add,add_sub_cancel]
  have hz : ‖atPhase z.arg-z‖≤‖z-atPhase t‖ := by
    rw [show atPhase z.arg-z=(1-(‖z‖:ℂ))*atPhase z.arg by rw [sub_mul,one_mul,atPhase_mul_arg],
        norm_mul,atPhase_norm,mul_one, ←Complex.ofReal_one,←Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    simpa [atPhase_norm] using abs_norm_sub_norm_le z (atPhase t)
  rw [hx] at hd
  linarith [mul_le_mul_of_nonneg_left
    ((norm_sub_le_norm_sub_add_norm_sub (atPhase z.arg) z (atPhase t)).trans
      (add_le_add hz (le_refl ‖z-atPhase t‖))) Real.pi_pos.le]

lemma phase_at (t:ℝ) : phase t = atPhase t := by simp [phase, atPhase, mul_comm]

lemma lag_arg (z:ℂ) (t:ℝ) : atPhase (t+lag z t) = atPhase z.arg := by
  rw [atPhase_add,lag,atPhase_arg,←atPhase_add,add_sub_cancel]

lemma lag_meas : Measurable (fun z:ℂ×ℝ => lag z.1 z.2) := by
  unfold lag atPhase
  fun_prop

namespace Pavement

variable (W:Pavement m L n k) (hm:0<m)
def centre (i:Site k) (x:Heights n) : ℝ :=
  block m false false (patchMap (W.T i) x)

def localObs (i:Site k) (θ:Site n → ℂ) (j:Site (4*m)) :=
  θ (W.T i j) / θ (W.T i (phaseCorner hm))

lemma obs_wrap (i:Site k) (x:Heights n) (t:ℝ) :
   W.localObs hm i (Sensor.wrap (fun j=>x j+t)) = readout hm (patchMap (W.T i) x) := by
   ext1 j
   simp only [localObs,Sensor.wrap,phase_at,readout]
   change atPhase _ / atPhase _ = atPhase (x _ - x _)
   simp only [atPhase,Complex.ofReal_sub,Complex.ofReal_add, ←Complex.exp_sub]
   congr 1
   ring

lemma obs_near (i:Site k) (x y:Heights n) (z:ℝ)
   (h:∀j,shellIdx (W.p i) j ≤ 3*m → x j-y j=z) :
   readout hm (patchMap (W.T i) x) = readout hm (patchMap (W.T i) y) := by
   ext1 j
   exact congrArg atPhase (show x _-x _ = y _-y _ by
     linarith [h _ (W.near i j), h _ (W.near i (phaseCorner hm))])

lemma centre_diff (i:Site k) (x y:Heights n) (z:ℝ)
   (h:∀j,shellIdx (W.p i) j ≤ 3*m → x j-y j=z) (hm:0<m) :
    W.centre i x - W.centre i y = z := by
  unfold centre block fullMean
  rw [←sub_div, ←sum_sub_distrib]
  simp only [Function.comp_apply]
  have he (j:Site m) :
     patchMap (W.T i) x (tile m false false j) -
       patchMap (W.T i) y (tile m false false j) = z :=
    h _ (W.near i _)
  simp [he]
  field_simp

lemma centre_inc (e:Site k×Site k) (he:e∈bonds k) (x:Heights n) :
    W.centre e.2 x - W.centre e.1 x = incL (W.T e.1) (W.a e) x := by
  rw [incL_apply,coarseInc,centre,centre]
  congr 1
  unfold block
  exact congrArg fullMean (funext fun j => congrArg x (W.neighbor e he j))

end Pavement

end Debye.Grid

