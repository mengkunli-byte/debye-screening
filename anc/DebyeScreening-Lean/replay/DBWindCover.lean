import DBWindReceipt
import DBWindBox

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Pins
open RealBox
variable {ι ν κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ν] [Fintype ν] [Fintype κ]
  {A B : RealBox ι} {X : RealBox ν} {F : (ι → ℝ) → ℝ} {T V O U : Finset ν}



lemma SameOn.windBill_eq {U : Finset ι} (h : SameOn A B U) (T : Finset ι)
    (F : (ι → ℝ) → ℝ) : windBill A U T F = windBill B U T F := by
  rw [windBill,windBill,h.fibre_eq sdiff_subset]
  simp only [h _ (Subset.refl _)]

namespace Quilt
open Reindex

variable (Q : Quilt ι κ) (e : ν ↪ ι) {i : κ} {p : ν} {r : ℝ}

def polarize (B : RealBox ι) (r : ℝ) : RealBox ι :=
  {B with mass := fun y => if y ∈ Q.stake then r else 0}

omit [DecidableEq ν] in
lemma energy (B : RealBox ι) (hm : Match e B X) (hd : Q.D i = univ.map e)
    (hc : Q.p i = e p) (hr : X.mass = 0) (r : ℝ) (x : ν → ℝ) :
    (within (Q.polarize B r) (univ.map e)).q (send e x) = X.q x + r * (x p)^2 := by
  have hq : Match e (Q.polarize B r) X := ⟨hm.coef,hm.act,hm.edge⟩
  rw [Reindex.energy e hq]
  have hu : (∑ j, (Q.polarize B r).mass (e j) * (x j)^2) = r * (x p)^2 := by
    rw [Fintype.sum_eq_single p]
    · have : e p ∈ Q.stake := hc ▸ Q.stake_center i
      simp only [polarize,this,↓reduceIte]
    intro j hj
    have hu : e j ∈ Q.D i := hd.symm ▸ mem_map_of_mem _ (mem_univ j)
    have : e j ∉ Q.stake := fun h =>
      hj (e.injective ((Q.stake_inside hu h).trans hc))
    simp [polarize,this]
  rw [hu]
  simp only [q,hr,Pi.zero_apply,zero_mul,sum_const_zero,zero_add,add_comm]

omit [DecidableEq ν] in
lemma weight (B : RealBox ι) (hm : Match e B X) (hd : Q.D i = univ.map e)
    (hc : Q.p i = e p) (hr : X.mass = 0) (r : ℝ) (x : ν → ℝ) :
    (within (Q.polarize B r) (univ.map e)).weight (send e x) =
      Real.exp (B.phaseSum 0-X.phaseSum 0) * X.weight x *
      Real.exp (-r*(x p)^2/2) := by
  rw [RealBox.weight,RealBox.weight,Q.energy e B hm hd hc hr r,
    ←Real.exp_add,←Real.exp_add]
  change Real.exp (B.phaseSum _ - _) = _
  rw [phase e B X hm.act x]
  congr 1
  ring

theorem cap (hm : Match e B X) (hd : Q.D i = univ.map e)
    (hc : Q.p i = e p) (hr : X.mass = 0) (hh : 0 ≤ r)
    (h : Admits X Tᶜ) (ha : ∀ j,0 ≤ X.activity j)
    (ht : p ∈ T) (hf : ∀ v,0 ≤ F v)
    (hi : Integrable (fun x => X.weight x * F (send e x))) :
    windBill (Q.cut B r) (univ.map e) (T.map e) F ≤
      (∫ x,X.weight x * F (send e x)) / fibre X Tᶜ 0 := by
  have hs := same_tile (Q.polarize B r) (D:=Q.D)
    (fun i _ j _ => Q.apart i j) i (mem_univ _)
  rw [hd] at hs
  change SameOn (Q.cut B r) _ _ at hs
  rw [hs.windBill_eq]
  refine bill_le e h ha ht (Real.exp_pos (B.phaseSum 0-X.phaseSum 0)) ?_ ?_ hf hi
  · intro x
    rw [Q.weight e B hm hd hc hr]
    exact mul_le_of_le_one_right
      (mul_nonneg (Real.exp_pos _).le (show 0 ≤ X.weight x from (Real.exp_pos _).le))
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (sq_nonneg _)) (by norm_num)))
  intro x hx
  rw [Q.weight e B hm hd hc hr]
  simp [hx]

end Quilt
end Debye.Pins
