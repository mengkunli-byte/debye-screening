import DBRatioShieldEnergy
open Finset
noncomputable section
namespace Debye.Grid
open Poisson

variable {Q q : Square} {j k : ℕ} {s : Fin j}
    {P : SquareBlock (order Q j) k} {d : ℝ}

def localEnergy (d R : ℝ) := stiffness d * (2 * (2*(R+3))^2 * (4*32)^2)

theorem energy_nonnegative (hd : 0 < d) (R : ℝ) : 0 ≤ localEnergy d R := by
  unfold localEnergy stiffness
  positivity

namespace Panel
variable (h : Panel Q q s P)

lemma neighbor {i v : Site (order Q j)} (e : step i v) :
    |level Q q j i - level Q q j v| ≤ mesh j := by
  have hi := level_le Q q i v
  have hv := level_le Q q v i
  rw [dist_sym,step_dist e] at hi
  rw [step_dist e] at hv
  exact abs_le.mpr ⟨by linarith only [hi],by linarith only [hv]⟩

lemma gradient {i v : Site (order Q j)} (e : step i v) :
    |cutoff Q q j i - cutoff Q q j v| ≤ 4*mesh j := by
  apply clip_lip.trans
  rw [←mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_sub_comm,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_mul_of_nonneg_left (neighbor e) (by norm_num)

include h

lemma active_edge {i v : Site (order Q j)} (e : step i v)
    (hne : cutoff Q q j i ≠ cutoff Q q j v) :
    level Q q j i ≤ q.radius+7/4 ∧ level Q q j v ≤ q.radius+7/4 := by
  have ht := abs_le.mp (neighbor (Q:=Q) (q:=q) (j:=j) e)
  by_cases hi : cutoff Q q j i = 0
  · have hv := active (show cutoff Q q j v ≠ 0 from fun hv => hne (hi.trans hv.symm))
    constructor <;> linarith only [hv,h.small,ht.2]
  have hx := active hi
  constructor <;> linarith only [hx,h.small,ht.1]

theorem caccioppoli (hd : 0 < d) {p : Site (order Q j)} (hp : p ∉ P.points)
    (A : ℝ) :
    (box (order Q j) d A 0 .D).q (cutoff Q q j * P.response d p)
      ≤ localEnergy d q.radius * (mesh j)^2 := by
  have hm : 0 ≤ mesh j := by unfold mesh; positivity
  have hk : 0 ≤ stiffness d := by unfold stiffness; positivity
  let f (e : Site (order Q j) × Site (order Q j)) :=
    (cutoff Q q j e.1 - cutoff Q q j e.2)^2 * P.response d p e.1 * P.response d p e.2
  have hf : ∀ i v,step i v → f (i,v) ≠ 0 → i ∈ P.points ∧
      f (i,v) ≤ (4 * mesh j)^2 * (32 * mesh j) * (32 * mesh j) := by
    intro i v e he
    have hp' : cutoff Q q j i ≠ cutoff Q q j v := fun h => he (by simp [f,h])
    obtain ⟨hi,hv⟩ := h.active_edge e hp'
    refine ⟨h.inside hi,(le_abs_self _).trans ?_⟩
    unfold f
    rw [abs_mul,abs_mul,abs_pow]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
      (gradient e) 2) (h.near hd hp hi) (abs_nonneg _) (by positivity))
      (h.near hd hp hv) (abs_nonneg _) (by positivity)
  rw [RealBox.caccioppoli,SquareBlock.response,P.restricted_zero hd A _ _ (by
    intro i he; simp [h.zero he]),zero_add]
  refine (mul_le_mul_of_nonneg_left (edge_cap (by positivity) hf) hk).trans ?_
  rw [localEnergy,P.count,Nat.cast_pow]
  have hu := pow_le_pow_left₀ (by positivity) h.upper 2
  have hx := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ stiffness d * (2 * (4*32)^2) * (mesh j)^2 by positivity)
  nlinarith only [hx]

end Panel
end Debye.Grid
