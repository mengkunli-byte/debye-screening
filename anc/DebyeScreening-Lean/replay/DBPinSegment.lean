import DBPinDyadic
import DBSubVariance

/-! A unit row readout and its comparison with the surrounding square.
The first, local, inter-scale step needs no susceptibility input. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid
open RealBox Shell Pins
variable {n k m l : ℕ} {d z bK C A : ℝ}

def segmentPrice (d C : ℝ) :=
  40^11 * (4096 / stiffness d + twelfthPrice (4096 / stiffness d)) +
    3/2 * SquareBlock.meanPrice d C

lemma segmentPrice_pos (hd : 0 < d) (hc : 0 ≤ C) : 0 < segmentPrice d C := by
  have h₁ := twelfthPrice_pos (4096 / stiffness d)
  have h₂ := SquareBlock.meanPrice_pos d hc
  have hk : 0 < stiffness d := by unfold stiffness;positivity
  unfold segmentPrice
  positivity

lemma square_var_free (p : Site m) (hd : 0 < d) (ha : 0 ≤ A)
    (u : Heights m) (hu : ∑ i, u i = 0)
    {V : ℝ} (hv : 0 ≤ V) (hp : ∀ x,(fieldSum u x)^2 ≤ V * grad x) :
    (∫ x,(fieldSum u x)^2 ∂freeLaw p d A) ≤ V / stiffness d := by
  have hk : 0 < stiffness d := by unfold stiffness;positivity
  apply (true_bare p hd ha _ hu).trans
  refine dual_from_primal (anchored p d hd) _ _ (by positivity) ?_
  intro x
  rw [source_apply,anchor_q,neumann_cost]
  apply (hp x).trans
  calc
    _ = V / stiffness d * (stiffness d * grad x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

namespace SquareBlock
variable (P : SquareBlock m n) (j : Fin n)

def probeRow : LinearReading (Site m) where
  toFun x := rowMean (x ∘ P.put) j
  map_add' x y := by simp [rowMean,sum_add_distrib,add_div]
  map_smul' a x := by simp [rowMean,←mul_sum,mul_div_assoc]

def sites := univ.image (fun i => P.put (i,j))

lemma probe_meas : Measurable (P.probeRow j) :=
  (P.probeRow j).continuous_of_finiteDimensional.measurable

lemma probe_strip (x y : Heights m) (e : ∀ i∈P.sites j,x i=y i) :
    P.probeRow j x = P.probeRow j y := by
  apply congrArg (· / (n:ℝ))
  exact sum_congr rfl fun i _ => e _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

lemma probe_add (x : Heights m) (a : ℝ) :
    P.probeRow j (fun i => x i + a) = P.probeRow j x + a := by
  have hn : 0 < n := j.pos
  simp only [probeRow,LinearMap.coe_mk,AddHom.coe_mk,rowMean,Function.comp_apply,
    sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,add_div]
  field_simp

lemma vec_mean (x : Heights m) : fieldSum P.vec x = fullMean (x ∘ P.put) := by
  have eq (i : Site n) : P.vec (P.put i) = ((n:ℝ)^2)⁻¹ := by
    rw [vec,ite_eq_left (show P.put i ∈ P.points from mem_map.mpr ⟨_,mem_univ _,rfl⟩)]
  rw [fieldSum,←P.restrict_sum (fun i => P.vec i * x i) (by intro i hi; simp [vec,hi])]
  simp only [eq,fullMean,Function.comp_apply,←mul_sum,div_eq_inv_mul]

def remVolt := LinearReading.volt (P.probeRow j) - P.vec

lemma rem_read (x : Heights m) : fieldSum (P.remVolt j) x =
    P.probeRow j x - fieldSum P.vec x := by
  rw [remVolt,fieldSum_minus,←LinearReading.repr]

lemma rem_zero : (∑ i,P.remVolt j i) = 0 := by
  have h := P.rem_read j (fun _ => 1)
  have hp : P.probeRow j (fun _ => 1) = 1 := by
    simpa using P.probe_add j 0 1
  simpa [fieldSum,hp,P.sum_vec j.pos] using h

lemma rem_grad (x : Heights m) : (fieldSum (P.remVolt j) x)^2 ≤ grad (x ∘ P.put) := by
  rw [rem_read,vec_mean]
  exact trace_mean j.pos _ j

lemma rem12 (p : Site m) (hd : 0 < d) (ha : 0 ≤ A) :
    Moment12 (freeLaw p d A) (fieldSum (P.remVolt j))
      (4096 / stiffness d + twelfthPrice (4096 / stiffness d)) := by
  have hk : 0 < stiffness d := by unfold stiffness;positivity
  have hp (x : Heights m) : (fieldSum (P.remVolt j) x)^2 ≤ 4096 * grad x :=
    ((P.rem_grad j x).trans (P.grad_le x)).trans
      (le_mul_of_one_le_left (grad_nonneg _) (by norm_num))
  simpa [Moment12] using free_twelfth (C:=4096 / stiffness d) p hd ha _ (P.rem_zero j)
    (by positivity) (fun x => (hp x).trans (anchor_grad p hd x)) zero_lt_one
    (by simpa using square_var_free p hd ha _ (P.rem_zero j) (by norm_num) hp)

lemma segment12 (p : Site m) (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n) :
    Moment12 (freeLaw p d (rowAct d z bK n))
      (fun x => P.probeRow j x - fullMean x) (segmentPrice d C) := by
  have hi := P.mean12 p hd ha hc h hn le_rfl
  rw [div_self (by positivity : (n:ℝ) ≠ 0),mul_one] at hi
  refine (P.rem12 j p hd ha).add hi ((P.probe_meas j).sub (by unfold fullMean;fun_prop))
    (fun x => ?_) le_rfl
  rw [P.rem_read,fieldSum_minus,whole_read]
  ring

end SquareBlock
end Debye.Grid
