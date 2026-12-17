import DBMassOrder
import DBRatioReveal

/-! Increasing the precision by any list of nonnegative rank-one forms
decreases every loss having the polarized rank-one property. This covers
both real second moments and angular moments. -/
open MeasureTheory Finset
noncomputable section
namespace Debye
open RealBox Grid

lemma Aligned.Raises.twist {ι : Type} [Fintype ι] {A B : Aligned ι} (h : A.Raises B)
    (c : ι → ℝ) :
    KernelPSD (fun u v => A.weight 0 (c+u+v) * B.weight 0 (u-v)) := by
  induction h with
  | refl =>
    let y := fun u => (2:ℝ)⁻¹ • c+u
    convert A.replica_psd y 0 using 1
    funext u v
    have he : y u + y v = c+u+v := by
      ext i
      simp only [y,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    simp [y]
  | @step B h s hs L ih =>
    convert (ih.mul_exp (mul_nonneg (by norm_num : (0:ℝ)≤2) hs) (fun x => L x)).diag
      (fun u => Real.exp (-s*(L u)^2)) using 1
    funext u v
    rw [B.increased_weight hs,map_sub]
    simp only [mul_assoc,←Real.exp_add]
    ring_nf

namespace Pins
variable {n : ℕ} {A B : RealBox (Site n)}

lemma Restore.loss (h : Restore A B)
    (u : Heights n) {L : ℝ → ℝ} (hL : Admissible L) :
    (∫ x, L (fieldSum u x) ∂B.law) ≤ ∫ x, L (fieldSum u x) ∂A.law := by
  have hm := hL.meas.comp (show Measurable (fieldSum u) by unfold fieldSum; fun_prop)
  rw [B.eval,A.eval,div_le_div_iff₀ (B.Z_pos h.top) (A.Z_pos h.bot),mul_comm _ A.Z]
  refine (replica_real (Site n)).cross (A.weight_cont.measurable.mul hm)
    A.weight_cont.measurable B.weight_cont.measurable (B.weight_cont.measurable.mul hm)
    (Mass.loss_int_box A h.bot u hL) (A.weight_int h.bot) (B.weight_int h.top)
    (Mass.loss_int_box B h.top u hL) ?_
  intro c
  obtain ⟨f,hf⟩ := hL.rank
  let Y (x : Heights n) := fieldSum u x + fieldSum u c / 2
  have ht := h.raises.twist c
  rw [A.aligned_weight h.pos,B.aligned_weight h.top_pos] at ht
  convert ht.diag (fun x => f (Y x)) using 1
  funext v w
  have e1 : fieldSum u (c+v+w) = Y v + Y w := by
    simp only [Y,fieldSum,Pi.add_apply,mul_add,sum_add_distrib]; ring
  have e2 : fieldSum u (v-w) = Y v - Y w := by
    simp only [Y,fieldSum,Pi.sub_apply,mul_sub,sum_sub_distrib]; ring
  rw [e1,e2,←hf]
  ring

end Pins
end Debye
