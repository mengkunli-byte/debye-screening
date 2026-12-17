import DBRatioJumpBound
import DBRatioCostLip
import DBRatioGap
/-! A scalar reading of the two conditional wave factors. Mean jump cost
and single-source jump energy enter separately. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

def oldZ (B : RealBox ι) (I : Finset ι) (x : ι → ℝ) :=
  waveFactor B I (extension B I x)

def newZ (B : RealBox ι) (I X : Finset ι) (x : ι → ℝ) :=
  waveFactor B (I\X) (extension B (I\X) (wipe I x))

structure PhaseWindow (a : ι → ℝ) (C L : ℝ) (Z : (ι → ℝ) → ℝ) : Prop where
  upper : ∀ x, |Z x| ≤ C
  lower : ∀ x, 1 ≤ C * Z x
  slope : CoordLip (fun i => L * a i) Z

def jumpRate (B : RealBox ι) (I X : Finset ι) (x : ι → ℝ) :=
  Real.exp (-B.q (jump B I X x)/2)

def spike (B : RealBox ι) (I X : Finset ι) (a : ι → ℝ) (R : ℝ) :=
  ∀ p : ι, B.q (jump B I X (Pi.single p 1)) ≤ (R*a p)^2

variable {a : ι → ℝ} {C L R : ℝ}

lemma spike.rate (hr : spike B I X a R) (h : Admits B I)
    (ha : 0 ≤ a) (hR : 0 ≤ R) :
    CoordLip (fun i => R*a i) (jumpRate B I X) := by
  intro p x y he
  apply h.gauss_lip _ _ (mul_nonneg (mul_nonneg hR (ha p)) (abs_nonneg _))
  rw [jump_delta h _ _ _ _ he,mul_pow,sq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (hr p) (sq_nonneg _)

lemma price_scalar {x y u v r s t : ℝ} (hc : 0 ≤ C) (hl : 0 ≤ L)
    (_hR : 0 ≤ R) (ht : 0 ≤ t)
    (hy : |y| ≤ C) (hu : 1 ≤ C*u) (hv : 1 ≤ C*v)
    (hs : |r| ≤ 1) (hm : |r-s| ≤ R*t)
    (hx : |x-y| ≤ L*t) (hh : |u-v| ≤ L*t) :
    |r*(x/u)-s*(y/v)| ≤ ((C+C^3)*L+C^2*R)*t := by
  have hp : 0 < v := pos_of_mul_pos_right (zero_lt_one.trans_le hv) hc
  have h1 : |y/v| ≤ C^2 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hy.trans (by rw [sq,mul_assoc];exact le_mul_of_one_le_right hc hv)
  have h2 : |x/u-y/v| ≤ (C+C^3)*L*t := by
    simpa only [mul_one] using ratio_gap hc hl zero_le_one ht hu hv
      (by simpa using hy) (by simpa using hx) hh
  rw [show r*(x/u)-s*(y/v) = r*(x/u-y/v)+(y/v)*(r-s) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hs h2 (abs_nonneg _) zero_le_one)
    (mul_le_mul h1 hm (abs_nonneg _) (sq_nonneg _))).trans_eq (by ring)

lemma offer_slope (h : Admits B I) (hb : ∀ i,0 ≤ B.activity i) (hx : X ⊆ I)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (ho : PhaseWindow a C L (oldZ B I)) (hn : PhaseWindow a C L (newZ B I X))
    (hr : spike B I X a R) :
    CoordLip (fun i => toll B I X * ((C+C^3)*L+C^2*R)*a i) (offer B I X) := by
  intro p x y he
  have hg : |jumpRate B I X x| ≤ 1 := by
    rw [jumpRate,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith only [h.q_nn (jump B I X x)])
  have hl := price_scalar hC hL hR (mul_nonneg (ha p) (abs_nonneg (x p-y p)))
    (hn.upper y) (ho.lower x) (ho.lower y) hg
    (by rw [←mul_assoc];exact hr.rate h ha hR p x y he)
    (by rw [←mul_assoc];exact hn.slope p x y he)
    (by rw [←mul_assoc];exact ho.slope p x y he)
  simp only [offer_exact h hb hx,mul_assoc,←mul_sub,abs_mul,abs_of_pos (toll_pos h X)]
  apply mul_le_mul_of_nonneg_left _ (toll_pos h X).le
  simpa only [mul_assoc,jumpRate,newZ,oldZ] using hl

end Debye.Pins
