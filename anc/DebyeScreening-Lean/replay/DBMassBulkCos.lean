import DBMassShell
import DBPressureFinal
import DBFiniteTheorem
import DBPinExchange
import DBAnglePositive
noncomputable section
open MeasureTheory Filter Topology Finset
namespace Debye.Mass
open Grid Cross Press

variable {d : ℝ} {n N : ℕ}

/-- A numerical bulkTotal, independent of the dimension witness and pin. -/
def bulkTotal (d z : ℝ) (n N : ℕ) : ℝ :=
  if hn : 0 < n then
    let a := act d 1 (renorm d) (mesh N)
    ∫ x, a * ∑ i, Real.cos (x i) ∂freeLaw (⟨0,hn⟩,⟨0,hn⟩) d (z*a)
  else 0

lemma total_eq (hd : 0 < d) (z : ℝ) (p : Site n) :
    bulkTotal d z n N =
      let a := act d 1 (renorm d) (mesh N)
      ∫ x, a * ∑ i, Real.cos (x i) ∂freeLaw p d (z*a) := by
  have hn : 0 < n := Fin.pos p.1
  rw [bulkTotal,dite_eq_left hn]
  dsimp only
  rw [freeLaw_eq _ p hd]

lemma total_mesh (hd : 0 < d) (z : ℝ) (q : Square) (hN : 0 < N) :
    bulkTotal d z (order q N) N = first (neumann d z (renorm d) q N) (collar q).window := by
  have ha : 0 < mesh N := by unfold mesh; positivity
  have hs (i : Site (order q N)) (y : Plane) (hy : y ∈ cell q.center (mesh N) i) :
      (collar q).window y = 1 := by
    have hi : y ∈ (collar q).inside := by
      have h := cell_subset q hN i (a:=y) (by simpa [mesh] using hy)
      change ‖y-q.center‖ < q.radius + 1
      change ‖y-q.center‖ < q.radius + 1 / (N:ℝ) at h
      exact h.trans_le (add_le_add_right (one_div_le_one_div_of_le zero_lt_one
        (show (1:ℝ) ≤ N by exact_mod_cast hN)) _ |>.trans (by simp))
    simp [Square.window, hi]
  have hm : Measurable (Marks.single (collar q).window) :=
    Complex.continuous_re.measurable.comp ((measurable_pi_apply _).comp measurable_snd)
  rw [total_eq hd z (seed q N),first,neumann,integral_map
    (sample_measurable _ _ _ _).aemeasurable hm.aestronglyMeasurable]
  dsimp only
  rw [show act d z (renorm d) (mesh N) = z * act d 1 (renorm d) (mesh N)
    by unfold act; ring]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    have e := tilt_phase q.center ha d (renorm d) 1 0 .N _ hs x
    simpa [RealBox.phaseSum,box,Marks.single,sample,coupling,act,mul_sum] using e

lemma total_limit (A : Atlas d) (z : ℝ) (q : Square) :
    Tendsto (fun N => bulkTotal d z (order q N) N) atTop (𝓝 (A.F .N q z)) := by
  have he := first_linear (A.ok z .N q) A.hd A.hd1 (collar q).window
    (fun _ : Fin 1 => 1) (fun _ => q.window) (by
      filter_upwards [ae_restrict_mem (Energy.inside_meas q)] with x hx
      simpa using collar_agrees q x hx)
  have hp := A.prob z .N q
  have hn : A.F .N q z = (markAvg (A.M z .N q) (collar q).window).re := by
    rw [← avg_eq (A.has z .N q),he]
    simp [Atlas.F]
  rw [hn]
  refine ((Complex.continuous_re.tendsto _).comp (A.net_limit (b:=.N) (by decide)
    z q (collar q).window)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have := neumann_prob A.hd z (renorm d) q N
  rw [total_mesh A.hd z q hN,avg_eq (neumann_has_exp A.hd z (renorm d) q N)]
  rfl

end Debye.Mass
