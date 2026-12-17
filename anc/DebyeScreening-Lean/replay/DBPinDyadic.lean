import DBPinTwelve
import DBRatioScale
import DBOracleTransfer
import DBHarmonicCost

/-! A high moment for each *individual* anchor. The loss factor
on adding twelfth moments is 3/2, smaller than the inflation 2 of the
successive shells. No tail version of reconstruction is required. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid
open RealBox Shell
variable {n k m l : ℕ} {d z bK C : ℝ}

def meanCost (d C : ℝ) := 4*C + twelfthPrice (4096 / stiffness d)

lemma meanCost_pos (d : ℝ) (hc : 0 ≤ C) : 0 < meanCost d C :=
  add_pos_of_nonneg_of_pos (by positivity) (twelfthPrice_pos _)

lemma anchor_grad (p : Site m) (hd : 0 < d) (x : Heights m) :
    4096 * grad x ≤ 4096/stiffness d * (anchor p d).q x := by
  have hk : 0 < stiffness d := by unfold stiffness; positivity
  rw [anchor_q,neumann_cost]
  apply le_trans (b:=4096/stiffness d * (stiffness d * grad x))
  · exact le_of_eq (by field_simp)
  gcongr
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma fieldSum_minus (u v x : Heights m) :
    fieldSum (u-v) x = fieldSum u x - fieldSum v x := by
  simp only [fieldSum,Pi.sub_apply,sub_mul,sum_sub_distrib]

def rowAct (d z bK : ℝ) (n : ℕ) := act d z bK (mesh n)

namespace SquareBlock
variable (P : SquareBlock m k) (Q : SquareBlock m l)

lemma shell12 (p : Site m) (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C)
    (hn : 16 ≤ n) (hk : n ≤ k) (hl : k ≤ l)
    (hs : P.points ⊆ Q.points) (ht : l ≤ 16*k) :
    Moment12 (freeLaw p d (rowAct d z bK n))
      (fieldSum (P.vec-Q.vec)) (meanCost d C * ((n:ℝ)/k)) := by
  have hn' : 0 < n := by omega
  have hk' := hn'.trans_le hk
  have hu : (∑ i, (P.vec-Q.vec) i) = 0 := by
    simp only [Pi.sub_apply,sum_sub_distrib,P.sum_vec hk',Q.sum_vec (hk'.trans_le hl),sub_self]
  have hg : 0 < stiffness d := by unfold stiffness; positivity
  refine free_twelfth (C:=4*C) p hd ha _ hu (by positivity)
    (fun x => (P.compare Q x hk' hl hs ht).trans (anchor_grad p hd x)) (by positivity) ?_
  have hw := h hn (hk.trans P.le) p _ (Or.inl hu)
  simp only [hu,chargeLoss,ite_true] at hw
  apply hw.trans
  apply (mul_le_mul_of_nonneg_left (P.norm_diff Q hk' hl) (by positivity :
    0 ≤ C * (n:ℝ)^2)).trans_eq
  field_simp

def meanPrice (d C : ℝ) := 4 * 40^11 * meanCost d C

lemma meanPrice_pos (d : ℝ) (hc : 0 ≤ C) : 0 < meanPrice d C :=
  mul_pos (by norm_num) (meanCost_pos d hc)

def whole (m : ℕ) : SquareBlock m m := ⟨(0,0),by simp,by simp⟩

lemma whole_vec (m : ℕ) : (whole m).vec = fun _ => ((m:ℝ)^2)⁻¹ := by
  ext i
  have h : i ∈ (whole m).points := by simp [inside,whole]
  simp [vec,h]

lemma whole_read (x : Heights m) : fieldSum (whole m).vec x = fullMean x := by
  simp only [whole_vec,fieldSum,←mul_sum,fullMean,div_eq_inv_mul]

theorem mean12 {k : ℕ} (P : SquareBlock m k) (p : Site m) (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n) (hk : n ≤ k) :
    Moment12 (freeLaw p d (rowAct d z bK n))
      (fieldSum (P.vec-(whole m).vec)) (meanPrice d C * ((n:ℝ)/k)) := by
  have hn' : 0 < n := by omega
  have hk' := hn'.trans_le hk
  have h₀ := meanCost_pos d hc
  by_cases he : m ≤ 2*k
  · have hs : P.points ⊆ (whole m).points := fun i _ => by simp [inside,whole]
    have hh := P.shell12 (whole m) p hd ha hc h hn hk P.le hs (by omega)
    refine ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    unfold meanPrice
    linarith only [h₀]
  let U := P.enlarge (show 2*k ≤ m by omega)
  have hs : P.points ⊆ U.points := P.enlarge_sub _ (by omega)
  have hs' := P.shell12 U p hd ha hc h hn hk (by omega) hs (by omega)
  have hi := mean12 U p hd ha hc h hn (by omega)
  refine hs'.add hi (by unfold fieldSum;fun_prop) ?_ ?_
  · intro x
    simp only [fieldSum_minus]
    ring
  · push_cast
    unfold meanPrice
    field_simp
    norm_num
termination_by m-k
decreasing_by omega

end SquareBlock
end Debye.Grid
