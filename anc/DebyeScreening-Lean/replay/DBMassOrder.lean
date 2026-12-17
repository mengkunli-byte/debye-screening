import DBRiskGeneral
import DBOracleBulk
/-! Joint mass/inhomogeneous-activity order for the Neumann lattice. -/
noncomputable section
open MeasureTheory Finset Real Filter
namespace Debye.Mass
open Grid RealBox
variable {n : ℕ} {d s t : ℝ} {a b : Heights n}

def tuned (d t : ℝ) (a : Heights n) : RealBox (Site n) :=
  {box n d 0 t .N with activity := a}

lemma tuned_const (n : ℕ) (d t a : ℝ) :
    tuned d t (fun _ : Site n => a) = box n d a t .N := rfl

lemma tuned_ground (hd : 0 < d) (ht : 0 < t) (a : Heights n) :
    (tuned d t a).Grounded := grounded n d 0 t .N hd ht.le (Or.inr ht)

lemma shift_psd (d : ℝ) (hst : s ≤ t) (ha : 0 ≤ a) (hb : a ≤ b) (c : Heights n) :
    KernelPSD (fun u v => (tuned d s a).weight (c+u+v) * (tuned d t b).weight (u-v)) := by
  let K (u v : Heights n) := (tuned d s a).weight (c+u+v) * (tuned d s b).weight (u-v)
  have h0 : KernelPSD K := by
    simpa only [K,tuned,weight,attenuation,Pi.zero_apply,add_zero,phaseSum]
      using! (tuned d s b).attenuation_psd a 0 ha hb c
  have step (S : Finset (Site n)) :
      KernelPSD (fun u v => K u v * exp (∑ i ∈ S,-(t-s)/2 * (u i - v i)^2)) := by
    induction S using Finset.induction_on with
    | empty => simpa using h0
    | @insert i S hi ih =>
      convert (ih.mul_exp (sub_nonneg.mpr hst) (fun u => u i)).diag
        (fun u => exp (-(t-s)/2*(u i)^2)) using 1
      funext u v
      simp only [sum_insert hi,mul_assoc,← exp_add]
      congr 2
      ring
  convert step univ using 1
  funext u v
  unfold K
  rw [mul_assoc]
  congr 1
  simp only [tuned,weight,box,q,ite_false,reduceCtorEq,add_zero,phaseSum,Pi.sub_apply,←exp_add,
    ←mul_sum]
  congr 1
  ring

lemma loss_int_box (B : RealBox (Site n)) (hg : B.Grounded)
    (u : Heights n) {L : ℝ → ℝ} (hL : Admissible L) :
    Integrable (fun x => B.weight x * L (fieldSum u x)) := by
  apply hL.int (B.weight_int hg) (B.weight_nonneg) (by unfold fieldSum; fun_prop)
  simpa only [sub_zero] using B.raw_square hg u 0

lemma loss_order (hd : 0 < d) (hs : 0 < s) (hst : s ≤ t)
    (ha : 0 ≤ a) (hb : a ≤ b) (u : Heights n) {L : ℝ → ℝ} (hL : Admissible L) :
    (∫ x, L (fieldSum u x) ∂(tuned d t b).law) ≤
      ∫ x, L (fieldSum u x) ∂(tuned d s a).law := by
  let A := tuned d s a
  let B := tuned d t b
  have hA := tuned_ground hd hs a
  have hB := tuned_ground hd (hs.trans_le hst) b
  have hm := hL.meas.comp (show Measurable (fieldSum u) by unfold fieldSum; fun_prop)
  rw [B.eval,A.eval,div_le_div_iff₀ (B.Z_pos hB) (A.Z_pos hA), mul_comm _ A.Z]
  refine (replica_real (Site n)).cross (A.weight_cont.measurable.mul hm) A.weight_cont.measurable
    B.weight_cont.measurable (B.weight_cont.measurable.mul hm)
    (loss_int_box A hA u hL) (A.weight_int hA) (B.weight_int hB) (loss_int_box B hB u hL) ?_
  intro c
  obtain ⟨f,hf⟩ := hL.rank
  let Y (x : Heights n) := fieldSum u x + fieldSum u c / 2
  convert (shift_psd d hst ha hb c).diag (fun x => f (Y x)) using 1
  funext v w
  have e1 : fieldSum u (c+v+w) = Y v + Y w := by
    simp only [Y,fieldSum,Pi.add_apply,mul_add,sum_add_distrib]; ring
  have e2 : fieldSum u (v-w) = Y v - Y w := by
    simp only [Y,fieldSum,Pi.sub_apply,mul_sub,sum_sub_distrib]; ring
  dsimp only [A,B]
  rw [e1,e2,← hf]
  ring

end Debye.Mass
