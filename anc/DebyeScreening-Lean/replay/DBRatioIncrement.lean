import DBRatioSquareLaw
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Grid
open Poisson RealBox
namespace SquareBlock
variable {n k : ℕ} (P : SquareBlock n k) {d : ℝ}

theorem lift_add (hd : 0 < d) (x y : Heights n) (t : ℝ) :
    P.lift d (x + t • y) = P.lift d x + t • P.lift d y := by
  let B := box k d 0 0 .D
  have hg : B.Grounded := grounded _ d _ _ .D hd le_rfl (Or.inl rfl)
  have he : P.correct d (x + t • y) = P.correct d x + t • P.correct d y := by
    apply (B.action_bijective hg).1
    unfold correct
    rw [B.action_solve hg,map_add B.action,map_smul B.action,B.action_solve hg,B.action_solve hg]
    apply LinearMap.ext
    intro z
    rw [map_add,map_smul]
    rfl
  rw [lift,he,map_add,map_smul,lift,lift,smul_sub]
  abel

lemma response_far (hd : 0 < d) {p : Site n} (hp : p ∉ P.points)
    (hf : ∀ i ∈ P.points, ¬step i p ∧ ¬step p i) :
    P.response d p = Pi.single p 1 := by
  have he : P.correct d (Pi.single p 1) = 0 := by
    let B := box k d 0 0 .D
    have hg : B.Grounded := grounded _ d _ _ .D hd le_rfl (Or.inl rfl)
    apply (B.action_bijective hg).1
    rw [correct,B.action_solve hg,map_zero]
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply,RealBox.action_apply,polar_lap]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ P.points
    · have hip : i ≠ p := fun e => hp (e ▸ hi)
      rw [lap,four_sum]
      have e1 (v) : (if step i v then (Pi.single p 1 : Heights n) v else 0) = 0 := by
        by_cases hv : v = p
        · simp [hv,(hf i hi).1]
        simp [hv]
      have e2 (v) : (if step v i then (Pi.single p 1 : Heights n) v else 0) = 0 := by
        by_cases hv : v = p
        · simp [hv,(hf i hi).2]
        simp [hv]
      simp only [e1,e2,zeroExt_node]
      simp [hip]
    simp [inject_out _ _ _ hi]
  simp [response,lift,he]

end SquareBlock

variable {Q q : Square} {j k : ℕ} {s : Fin j}
    {P : SquareBlock (order Q j) k} {d A : ℝ}

namespace Panel
variable (h : Panel Q q s P)
include h

theorem far (hd : 0 < d) {f : Heights (order Q j) → ℝ} (hf : Local Q q j f)
    (p : Site (order Q j)) (hp : p ∉ P.points) (hr : ¬ rim Q q s p)
    (x : Heights (order Q j)) (t : ℝ) :
    P.readout d A (x + t • Pi.single p 1) f = P.readout d A x f := by
  have hgt : patchRadius q s + mesh j < level Q q j p :=
    not_le.mp fun hle => hr ⟨mt (h.sites _).mp hp,hle⟩
  have ha : ∀ i ∈ P.points, ¬step i p ∧ ¬step p i := by
    intro i hi
    have hi' : level Q q j i ≤ patchRadius q s := (h.sites i).mpr hi
    constructor
    · intro e
      linarith only [hi',hgt,(abs_le.mp (neighbor (Q:=Q) (q:=q) (j:=j) e)).1]
    · intro e
      linarith only [hi',hgt,(abs_le.mp (neighbor (Q:=Q) (q:=q) (j:=j) e)).2]
  have hx (i) (hi : i ∈ P.points) :
      P.lift d (x + t • Pi.single p 1) i = P.lift d x i := by
    have hip : i ≠ p := fun e => hp (e ▸ hi)
    rw [P.lift_add hd]
    change (P.lift d x + t • P.response d p) i = _
    simp [P.response_far hd hp ha,hip]
  have hpj : P.projection (P.lift d (x + t • Pi.single p 1)) = P.projection (P.lift d x) :=
    funext fun i => hx _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  rw [SquareBlock.readout,SquareBlock.readout,hpj]
  apply integral_congr_ae
  filter_upwards with u
  congr 1
  apply hf
  intro i hi
  rw [SquareBlock.fill,SquareBlock.fill,Pi.add_apply,Pi.add_apply,hx i
    (h.inside (by linarith only [h.deep hi]))]

theorem far_patch (hd : 0 < d) {f : Heights (order Q j) → ℝ} (hf : Local Q q j f)
    (p : Site (order Q j)) (hr : ¬ rim Q q s p)
    (x y : Heights (order Q j)) (hxy : ∀ i,i ≠ p → x i = y i) :
    (box (order Q j) d A 0 .D).patch (inner Q q s) f x =
    (box (order Q j) d A 0 .D).patch (inner Q q s) f y := by
  by_cases hi : p ∈ P.points
  · have he : (cut (inner Q q s) x).2 = (cut (inner Q q s) y).2 :=
      funext fun i => hxy i.1 (fun e => i.2 ((h.sites i.1).mpr (e.symm ▸ hi)))
    rw [RealBox.patch,RealBox.patch,he]
  let t := x p - y p
  have he : x = y + t • Pi.single p 1 := by
    funext i
    by_cases hit : i = p
    · simp [hit,t]
    simp [hit,hxy i hit]
  rw [P.patch_eq A hd h.sites,P.patch_eq A hd h.sites,he,h.far hd hf p hi hr,
    h.far hd (show Local Q q j (fun _ => 1) from fun _ _ _ => rfl) p hi hr]

end Panel
end Debye.Grid
