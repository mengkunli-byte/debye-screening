import DBRatioExtension
import DBRatioSquareLaw
/-! Orthogonal decomposition with arbitrary old pins. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

omit [DecidableEq ι] in
lemma Admits.q_nn (h : Admits B I) (x : ι → ℝ) : 0 ≤ B.q x := by
  unfold q
  exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (h.2.1 i) (sq_nonneg _))
    (sum_nonneg fun _ _ => mul_nonneg h.1.le (sq_nonneg _))

lemma ext_pyth (h : Admits B I) (x : ι → ℝ) :
    B.q x = B.q (extension B I x) + B.q (x - extension B I x) := by
  have he := ext_test h x (x - extension B I x) (fun i hi => by
    simp [ext_out B I x i hi])
  have ha := B.q_add (extension B I x) (x-extension B I x)
  rwa [add_sub_cancel,he,mul_zero,add_zero] at ha

lemma ext_residue (h : Admits B I) (x : ι → ℝ) :
    B.q (x - extension B I x) ≤ B.q x := by
  exact (le_add_of_nonneg_left (h.q_nn _)).trans_eq (ext_pyth h x).symm

lemma ext_min (h : Admits B I) (x y : ι → ℝ) (he : ∀ i∉I,x i = y i) :
    B.q (extension B I x) ≤ B.q y := by
  have hh := ext_test h x (y - extension B I x) (fun i hi => by
    simp [ext_out B I x i hi, he i hi])
  have ha := B.q_add (extension B I x) (y-extension B I x)
  rw [add_sub_cancel,hh,mul_zero,add_zero] at ha
  exact (le_add_of_nonneg_right (h.q_nn _)).trans_eq ha.symm

omit [Fintype ι] in
lemma wipe_add (x y : ι → ℝ) : wipe H (x+y) = wipe H x + wipe H y := by
  ext i; by_cases hi : i ∈ H <;> simp [wipe,hi]

lemma polar_ground (x y : ι → ℝ) :
    (ground B H).polar x y = B.polar (wipe H x) (wipe H y) +
        2*∑ i ∈ H, x i * y i := by
  have he := (ground B H).q_add x y
  simp only [q_ground,wipe_add,B.q_add,Pi.add_apply,add_sq,sum_add_distrib,
    mul_assoc,← mul_sum] at he
  linarith

end Debye.Pins
