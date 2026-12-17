import DBWindSpring

open scoped Classical
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins.Winding
open RealBox

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] {I J S : Finset ι}
  {A B : RealBox ι} (W : Winding ι κ S)


def toll := 2 * Real.exp ((2*Real.pi)^2)

lemma toll_pos : 0 < toll := by unfold toll; positivity

variable {r : ℝ}

lemma spring_price (h : A.Grounded) (ha : ∀ i,0 ≤ A.activity i)
    (hs : W.Spring A r) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {v : S → ℝ} (hv : v ∈ W.chart) :
    W.mass A Sᶜ (put S v) * fibre A Sᶜ 0 ≤
      toll^Fintype.card κ * fibre A Sᶜ (put S v) * W.mass A Sᶜ 0 := by
  let y := put S v
  let M := Real.exp ((2*Real.pi)^2) ^ Fintype.card κ
  have hp u := (admits_all h Sᶜ).pos ha u
  have ht : toll^Fintype.card κ * fibre A Sᶜ y * W.mass A Sᶜ 0 =
      (fibre A Sᶜ y*M) * ((2:ℝ)^Fintype.card κ * W.mass A Sᶜ 0) := by
    unfold toll M
    rw [mul_pow]
    ring
  rw [ht]
  apply hasSum_le _ ((W.series h ha disjoint_compl_left y).mul_right _) ((W.alt_sum h ha).mul_left _)
  intro k
  obtain ⟨j,hj⟩ := W.round hv k
  have ht := hs 0 (k+alt j)
  rw [zero_add,W.amplitude_zero,mul_zero,Real.exp_zero,mul_one] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun j => fibre A Sᶜ (W.offset (k+alt j)))
      (fun _ _ => (hp _).le) (mem_univ j))
    (mul_nonneg (hp _).le (show 0 ≤ M from by unfold M; positivity)))
  rw [←ht]
  have hf : Real.exp (r*W.amplitude (W.offset (k+alt j))) ≤ Real.exp (r*W.amplitude (y+W.offset k)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj hr)
  calc
    _ ≤ (fibre A Sᶜ (y+W.offset k)*Real.exp (r*W.amplitude (y+W.offset k))) *
          fibre A Sᶜ (W.offset (k+alt j)) := by
      rw [mul_comm (fibre A Sᶜ (W.offset _)),←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (hp _).le) (hp _).le
    _ ≤ _ := by
      rw [hs y k]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (W.amplitude_max hv hr') (hp _).le) (hp _).le

lemma lift_price (h : Restore A B) (hs : W.Spring A r) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {v : S → ℝ} (hv : v ∈ W.chart) :
    W.mass B Sᶜ (put S v) ≤
      (toll^Fintype.card κ * W.mass B Sᶜ 0 / fibre A Sᶜ 0) * fibre A Sᶜ (put S v) := by
  have hm := W.dom h disjoint_compl_left (put S v)
  have hn := W.spring_price h.bot h.pos hs hr hr' hv
  have hp := (admits_all h.bot Sᶜ).pos h.pos 0
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ (W.pos h.bot h.pos disjoint_compl_left 0)
  linarith only [mul_le_mul_of_nonneg_right hm hp.le,
    mul_le_mul_of_nonneg_right hn (W.pos h.top h.top_pos disjoint_compl_left 0).le]

end Debye.Pins.Winding

