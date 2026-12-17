import DBRatioPythagoras
/-! Dimension-free Lipschitz bound for the Gaussian factor,
without dividing by the norm of a possibly zero response. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

omit [DecidableEq ι] in
lemma Admits.gauss_slope (h : Admits B I) (x y : ι → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hp : B.q (y-x) ≤ s^2) :
    Real.exp (-B.q x/2) - Real.exp (-B.q y/2) ≤ s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set r := s+ε
  have hr : 0 < r := add_pos_of_nonneg_of_pos hs hε
  have hx := h.q_nn x
  rcases le_total 1 r with hl|hl
  · exact (sub_le_self _ (Real.exp_pos _).le).trans
      ((Real.exp_le_one_iff.mpr (by linarith)).trans hl)
  have hm : B.q (y-x) ≤ r^2 :=
    hp.trans (pow_le_pow_left₀ hs (by unfold r;linarith) 2)
  have ha := h.q_nn ((-r) • x + (y-x))
  rw [B.q_add,B.q_smul,B.polar_symm ((-r) • x),B.polar_scale,smul_eq_mul,B.polar_symm] at ha
  have hb := B.q_add x (y-x)
  rw [add_sub_cancel] at hb
  have hc : (-B.q x/2)-(-B.q y/2) ≤ r*(B.q x/2+1) := by
    apply le_of_mul_le_mul_left _ hr
    nlinarith only [ha,congrArg (fun z => r*z) hb,hm,mul_le_mul_of_nonneg_left hm hr.le,
      mul_le_mul_of_nonneg_left hl (sq_nonneg r)]
  let X := -B.q x/2
  let Y := -B.q y/2
  have hd : 1 - Real.exp (Y-X) ≤ r * Real.exp (-X) := by
    have he : X-Y ≤ r*(-X+1) := by unfold X Y;linarith only [hc]
    exact (show 1 - Real.exp (Y-X) ≤ X-Y by linarith only [Real.add_one_le_exp (Y-X)]).trans
      (he.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hr.le))
  have hf := mul_le_mul_of_nonneg_right hd (Real.exp_pos X).le
  rwa [sub_mul,one_mul,←Real.exp_add,sub_add_cancel,
    mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at hf

omit [DecidableEq ι] in
lemma Admits.gauss_lip (h : Admits B I) (x y : ι → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hp : B.q (x-y) ≤ s^2) :
    |Real.exp (-B.q x/2) - Real.exp (-B.q y/2)| ≤ s := by
  have he : B.q (y-x) = B.q (x-y) := by simpa using B.q_smul (-1) (x-y)
  exact abs_sub_le_iff.mpr ⟨h.gauss_slope x y hs (he.trans_le hp), h.gauss_slope y x hs hp⟩

end Debye.Pins
