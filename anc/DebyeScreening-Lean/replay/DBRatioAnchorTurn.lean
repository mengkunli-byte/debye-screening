import DBRatioAnchorRisk

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins RealBox Shell
open scoped Classical
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}

variable {p : Site n} {I : Finset (Site n)}


open Real

def turn (P : SquareBlock n m) (B : RealBox (Site n)) (x : Heights n) : ℤ :=
  -Cross.wind (π/4) (centerH P B x)

def lifted (P : SquareBlock n m) (B : RealBox (Site n)) (x : Heights n) : Heights n :=
  fun i => x i + 2*π*(turn P B x:ℝ)

lemma turn_meas (P : SquareBlock n m) (h : Admits B P.points) :
    Measurable (turn P B) :=
  ((Cross.wind_meas _).comp (centerH_meas P h)).neg

lemma lifted_meas (P : SquareBlock n m) (h : Admits B P.points) :
    Measurable (lifted P B) := by
  have ht := (measurable_of_countable (fun k : ℤ => (k:ℝ))).comp (turn_meas P h)
  exact Measurable.of_eval fun i => (measurable_pi_apply i).add (ht.const_mul (2*π))

lemma lifted_period (hm : 0<m) (h : Admits (box n d A 0 .N) P.points)
    (x : Heights n) (k : ℤ) :
    lifted P (box n d A 0 .N) (fun i => x i+2*π*k) = lifted P (box n d A 0 .N) x := by
  ext i
  have hs := Cross.wind_shift (by positivity : 0 < π / 4) (centerH P (box n d A 0 .N) x) k
  rw [show 8*(π/4) = 2*π by ring] at hs
  simp only [lifted,turn,centerH_translate hm h,hs]
  push_cast
  ring

lemma lifted_value (h : Admits (box n d A 0 .N) P.points) (x : Heights n) (i : Site n) :
    extension (box n d A 0 .N) P.points (lifted P (box n d A 0 .N) x) i ^ 2 ≤
      2*oscillation P (box n d A 0 .N) i x ^ 2 + 2*π^2 := by
  let B := box n d A 0 .N
  let y := Cross.principal (π/4) (centerH P B x)
  have he : extension B P.points (lifted P B x) i = oscillation P B i x+y := by
    unfold lifted B
    rw [ext_translate h]
    simp only [turn,Int.cast_neg,oscillation,y,B,Cross.principal]
    ring
  have ha : |y| ≤ π := by
    obtain ⟨hl,hu⟩ := Cross.principal_bounds (show 0 < π/4 by positivity) (centerH P B x)
    unfold y
    rw [abs_le]
    constructor <;> linarith
  change extension B P.points (lifted P B x) i ^ 2 ≤ 2*oscillation P B i x ^ 2 + 2*π^2
  rw [he]
  nlinarith only [sq_nonneg (oscillation P B i x-y) ,sq_le_sq.mpr (ha.trans (le_abs_self _))]

lemma lifted_weight (P : SquareBlock n m) (x : Heights n) :
    (box n d A 0 .N).weight (lifted P (box n d A 0 .N) x) = (box n d A 0 .N).weight x := by
  simp [RealBox.weight,RealBox.phaseSum,RealBox.q,box,lifted,add_sub_add_right_eq_sub,
    mul_comm (2*π),Real.cos_add_int_mul_two_pi]

end Debye.Slits
