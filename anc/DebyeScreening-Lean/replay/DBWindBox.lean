import DBWindRename
import DBWindCut
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Pins
open RealBox
variable {ι ν κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ν] [Fintype ν] [Fintype κ]
  {A B : RealBox ι} {X : RealBox ν} {F : (ι → ℝ) → ℝ} {T V O U : Finset ν}

namespace Reindex
variable (e : ν ↪ ι)

def edges : ν × ν ↪ ι × ι :=
  ⟨fun x => (e x.1,e x.2), by
    intro x y h; exact Prod.ext (e.injective (congrArg Prod.fst h))
      (e.injective (congrArg Prod.snd h))⟩

structure Match (B : RealBox ι) (X : RealBox ν) : Prop where
  coef : B.K = X.K
  act : ∀ i,B.activity (e i) = X.activity i
  edge : (within B (univ.map e)).bonds = X.bonds.map (edges e)

omit [DecidableEq ι] [DecidableEq ν] in
lemma support_sum (g : ι → ℝ → ℝ) (hg : ∀ i,g i 0 = 0) (x : ν → ℝ) :
    (∑ i,g i (send e x i)) = ∑ j,g (e j) (x j) := by
  have h : (∑ i ∈ univ.map e,g i (send e x i)) = ∑ i,g i (send e x i) := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    rw [send_zero e x i (by simpa using hi),hg]
  rw [←h,sum_map]
  simp

omit [DecidableEq ι] [DecidableEq ν] in
lemma phase (B : RealBox ι) (X : RealBox ν) (ha : ∀ i,B.activity (e i) = X.activity i)
    (x : ν → ℝ) :
    B.phaseSum (send e x) = B.phaseSum 0 - X.phaseSum 0 + X.phaseSum x := by
  have h := support_sum e (fun i t => B.activity i * Real.cos t - B.activity i)
    (fun _ => by simp) x
  simp only [ha,sum_sub_distrib] at h
  simp only [phaseSum,Pi.zero_apply,Real.cos_zero,mul_one]
  linarith only [h]

omit [DecidableEq ν] in
lemma energy (h : Match e B X) (x : ν → ℝ) :
    (within B (univ.map e)).q (send e x) =
      (∑ i, B.mass (e i) * (x i)^2) +
      ∑ a ∈ X.bonds,X.K * (x a.1 - x a.2)^2 := by
  rw [q,h.edge,sum_map]
  congr 1
  · exact support_sum e (fun i t => B.mass i * t^2) (by intro; simp) x
  apply sum_congr rfl
  intro a _
  change B.K * (send e x (e a.1) - send e x (e a.2))^2 = _
  rw [send_at,send_at,h.coef]

lemma accurate (h : Match e B X) (hm : ∀ i ∈ V,B.mass (e i) = X.mass i)
    (hp : ∀ a ∈ B.bonds,(a.1 ∈ V.map e → a.2 ∈ univ.map e) ∧
      (a.2 ∈ V.map e → a.1 ∈ univ.map e)) :
    rat B (V.map e) (T.map e) = rat X V T := by
  rw [(same_cut B (univ.map e) (map_subset_map.mpr (subset_univ _)) hp).rat_eq]
  apply rat_eq e (c:=Real.exp (B.phaseSum 0 - X.phaseSum 0)) (Real.exp_pos _).ne'
  intro x hx
  have hh : (∑ i,B.mass (e i)*(x i)^2) = ∑ i,X.mass i*(x i)^2 := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ V
    · rw [hm i hi]
    simp [hx i hi]
  rw [weight,weight,←Real.exp_add,energy e h,hh]
  change Real.exp (B.phaseSum _ - _) = _
  rw [phase e B X h.act x]
  unfold q
  congr 1
  ring

end Reindex
end Debye.Pins
