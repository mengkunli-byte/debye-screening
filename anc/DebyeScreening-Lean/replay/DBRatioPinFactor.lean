import DBRatioPythagoras
import DBGridTilt
/-! Conditional fibres in patches with arbitrary zero pins. The phase of
the harmonic lift is not dropped: it is retained under the bare pinned law. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

def inner (B : RealBox ι) (I : Finset ι) (x : ι → ℝ) :=
  ∑ i∈I,B.activity i * Real.cos (x i)

def waveFactor (B : RealBox ι) (I : Finset ι) (θ : ι → ℝ) :=
  probe B.bare I (fun x => Real.exp (inner B I (θ+x)))

lemma wave_bare_pos (h : Admits B I) : 0 < fibre B.bare I 0 :=
  (show Admits B.bare I from h).pos (fun _ => le_rfl) _

lemma ext_shift (_h : Admits B I) (x : ι → ℝ) :
    fibre B I x = ∫ u, B.weight (extension B I x + put I u) := by
  rw [←integral_add_right_eq_self
    (fun u => B.weight (extension B I x + put I u)) (correction B I x)]
  simp only [extension,map_add]
  simp only [add_comm (put I _) (put I (correction B I x)),←add_assoc,
    sub_add_cancel,fibre]

lemma ext_split (h : Admits B I) (x : ι → ℝ) (u : I → ℝ) :
    B.weight (extension B I x + put I u) =
      Real.exp (inner B Iᶜ x-B.q (extension B I x)/2) *
      (B.bare.weight (put I u) * Real.exp (inner B I (extension B I x + put I u))) := by
  have hp : B.phaseSum (extension B I x + put I u) =
      inner B I (extension B I x + put I u) + inner B Iᶜ x := by
    rw [phaseSum,←sum_add_sum_compl I]
    apply congrArg (_+·)
    refine sum_congr rfl fun i hi => ?_
    simp only [Pi.add_apply,ext_out _ _ _ _ (mem_compl.mp hi),put_not _ (mem_compl.mp hi),add_zero]
  rw [weight,hp,B.q_add,ext_orth h x u,bare_weight,←Real.exp_add,←Real.exp_add]
  congr 1
  ring

lemma fibre_factor (h : Admits B I) (x : ι → ℝ) :
    fibre B I x =
      Real.exp (inner B Iᶜ x - B.q (extension B I x)/2) *
        (waveFactor B I (extension B I x) * fibre B.bare I 0) := by
  rw [ext_shift h]
  simp only [ext_split h,waveFactor,probe,integral_const_mul,
    div_mul_cancel₀ _ (wave_bare_pos h).ne']

lemma wave_ext_pos (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i) (x : ι → ℝ) :
    0 < waveFactor B I (extension B I x) := by
  have hp := h.pos ha x
  rw [fibre_factor h] at hp
  exact pos_of_mul_pos_left (pos_of_mul_pos_right hp (Real.exp_pos _).le)
    (wave_bare_pos h).le

end Debye.Pins
