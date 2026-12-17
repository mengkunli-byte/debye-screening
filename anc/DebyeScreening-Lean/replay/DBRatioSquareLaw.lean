import DBRatioCaccioppoli
import DBRatioOutput

/-! Exact disintegration in lattice coordinates: only the varying phases
of the conditional mean remain, against an aligned D-Gaussian. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye
open RealBox

lemma RealBox.q_add {ι : Type} [Fintype ι] (B : RealBox ι) (x y : ι → ℝ) :
    B.q (x+y) = B.q x + 2*B.polar x y + B.q y := by
  rw [←B.polar_diag,B.polar_add,B.polar_symm (x+y),B.polar_symm (x+y),
    B.polar_add,B.polar_add,B.polar_diag,B.polar_diag,B.polar_symm y x]
  ring

namespace Grid
variable {n k : ℕ} (P : SquareBlock n k) {d : ℝ} (A : ℝ)

def SquareBlock.projection (x : Heights n) (i : Site k) := x (P.put i)

def SquareBlock.fill (d : ℝ) (x : Heights n) (u : Heights k) :=
  P.lift d x + P.inject u

def weightPhase (θ u : Heights k) : ℝ := A * (∑ i, Real.cos (θ i + u i))

abbrev normalLaw (k : ℕ) (d : ℝ) := (box k d 0 0 .D).law

def SquareBlock.readout (d A : ℝ) (x : Heights n) (f : Heights n → ℝ) :=
  ∫ u, Real.exp (weightPhase A (P.projection (P.lift d x)) u) * f (P.fill d x u)
    ∂normalLaw k d

namespace SquareBlock

lemma projected (d : ℝ) (x : Heights n) (u : Heights k) (i : Site k) :
    P.fill d x u (P.put i) = P.projection (P.lift d x) i + u i := by
  rw [fill,Pi.add_apply,inject_put]; rfl

lemma outside (d : ℝ) (x : Heights n) (u : Heights k)
    (i : Site n) (hi : i ∉ P.points) : P.fill d x u i = x i := by
  rw [fill,Pi.add_apply,lift_out _ _ _ i hi,inject_out _ _ i hi,add_zero]

def exteriorTerm (d A : ℝ) (x : Heights n) :=
  (box n d A 0 .D).phaseSum (P.lift d x) -
  weightPhase A (P.projection (P.lift d x)) 0 - (box n d A 0 .D).q (P.lift d x)/2

lemma split_weight (hd : 0 < d) (x : Heights n) (u : Heights k) :
    (box n d A 0 .D).weight (P.fill d x u) =
      Real.exp (P.exteriorTerm d A x) * (box k d 0 0 .D).weight u *
        Real.exp (weightPhase A (P.projection (P.lift d x)) u) := by
  have hq : (box n d A 0 .D).q (P.fill d x u) =
      (box n d A 0 .D).q (P.lift d x) + (box k d 0 0 .D).q u := by
    rw [fill,RealBox.q_add,lift_ortho _ hd,q_inject _ _ _ 0]
    ring
  have he : (box n d A 0 .D).phaseSum (P.fill d x u) -
      (box n d A 0 .D).phaseSum (P.lift d x) =
      weightPhase A (P.projection (P.lift d x)) u -
      weightPhase A (P.projection (P.lift d x)) 0 := by
    let g (i : Site n) := A * Real.cos (P.fill d x u i) - A * Real.cos (P.lift d x i)
    have hg : ∀ i, i ∉ P.points → g i = 0 := by
      intro i hi
      simp [g,P.outside _ _ _ i hi,P.lift_out _ _ i hi]
    unfold phaseSum
    rw [←sum_sub_distrib]
    change (∑ i, g i) = _
    rw [←P.restrict_sum _ hg,weightPhase,weightPhase,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp [g,projected,projection]
  have hz : (box k d 0 0 .D).phaseSum u = 0 := by simp [phaseSum,box]
  rw [weight,weight,hq,hz,←Real.exp_add,←Real.exp_add,exteriorTerm]
  exact congrArg Real.exp (by linarith only [he])

variable {I : Site n → Prop}

def tagEquiv (h : ∀ i,I i ↔ i ∈ P.points) : Site k ≃ Subtype I :=
  Equiv.ofBijective (fun i => ⟨P.put i,(h _).mpr (mem_map.mpr ⟨i,mem_univ _,rfl⟩)⟩)
    ⟨fun i j hij => P.put.injective (congrArg Subtype.val hij),by
      rintro ⟨j,hj⟩
      obtain ⟨i,_,hi⟩ := mem_map.mp ((h j).mp hj)
      exact ⟨i,Subtype.ext hi⟩⟩

lemma change (h : ∀ i,I i ↔ i ∈ P.points)
    (d : ℝ) (x : Heights n) (F : Heights n → ℝ) :
    (∫ u, F (join I u (cut I x).2)) = ∫ u, F (P.fill d x u) := by
  let R := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (P.tagEquiv h)
  have hm : MeasurePreserving R volume volume :=
    volume_measurePreserving_piCongrLeft _ _
  have he (u : Heights k) :
      join I ((cut I (P.lift d x)).1 + R u) (cut I x).2 = P.fill d x u := by
    funext i
    rw [join_at]
    split
    next hi =>
      obtain ⟨j,_,rfl⟩ := mem_map.mp ((h i).mp hi)
      rw [projected]
      change P.lift d x (P.put j) + R u (P.tagEquiv h j) = _
      rw [show R u (P.tagEquiv h j) = u j from
        MeasurableEquiv.piCongrLeft_apply_apply (P.tagEquiv h) (β:=fun _ => ℝ) u j]
      rfl
    next hi =>
      rw [outside _ _ _ _ i (mt (h i).mpr hi)]; rfl
  let g (u : InPatch I) := F (join I u (cut I x).2)
  change (∫ u, g u) = _
  rw [← integral_add_left_eq_self g ((cut I (P.lift d x)).1),← hm.integral_comp']
  simp only [g,he]

theorem readout_eq (hd : 0 < d) (h : ∀ i,I i ↔ i ∈ P.points)
    (x : Heights n) (f : Heights n → ℝ) :
    (∫ u,(box n d A 0 .D).slice I (cut I x).2 u * f (join I u (cut I x).2)) =
      Real.exp (P.exteriorTerm d A x) * (box k d 0 0 .D).Z * P.readout d A x f := by
  unfold RealBox.slice
  rw [P.change h d x (fun y => (box n d A 0 .D).weight y * f y)]
  let B := box k d 0 0 .D
  have hn := B.Z_pos (grounded k d _ _ _ hd le_rfl (Or.inl rfl))
  rw [readout,normalLaw,law,tilt_eval (fun u => (B.weight_pos u).le)
    B.weight_cont.measurable.aemeasurable]
  change _ = _ * B.Z * (_ / B.Z)
  rw [mul_assoc,mul_div_cancel₀ _ hn.ne',←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [P.split_weight A hd]
  ring

theorem patch_eq (hd : 0 < d) (h : ∀ i,I i ↔ i ∈ P.points)
    (x : Heights n) (f : Heights n → ℝ) :
    (box n d A 0 .D).patch I f x =
      P.readout d A x f / P.readout d A x (fun _ => 1) := by
  have he := P.readout_eq A hd h x (fun _ => 1)
  simp only [mul_one] at he
  rw [patch,patchMean,P.readout_eq A hd h,he,mul_div_mul_left]
  exact mul_ne_zero (Real.exp_pos _).ne'
    ((box k d 0 0 .D).Z_pos (grounded k d _ _ _ hd le_rfl (Or.inl rfl))).ne'

end SquareBlock
end Grid
end Debye
