import DBMotion
import DBLaplacian
import DBSourceIntegral
import DBTwistLocal
import Mathlib.Tactic.LinearCombination

/-! Pullback intertwines the two real derivatives and preserves the energy. -/
open MeasureTheory
noncomputable section
namespace Debye.Motion
open Test

variable (T : Motion)

private lemma coord (f : Test) (v x : Plane) :
    (f.dir v).1 x = v.1 * (f.dir e₁).1 x + v.2 * (f.dir e₂).1 x := by
  change fderiv ℝ f.1 x v = v.1 * fderiv ℝ f.1 x e₁ + v.2 * fderiv ℝ f.1 x e₂
  conv_lhs => rw [show v = v.1 • e₁ + v.2 • e₂ by ext <;> simp [e₁,e₂]]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

private lemma diag (f : Test) (v x : Plane) :
    ((f.dir v).dir v).1 x = v.1^2 * ((f.dir e₁).dir e₁).1 x +
      v.2^2 * ((f.dir e₂).dir e₂).1 x +
      (v.1*v.2) * (((f.dir e₁).dir e₂).1 x + ((f.dir e₂).dir e₁).1 x) := by
  have h : f.dir v = ((f.dir e₁).scale v.1).plus ((f.dir e₂).scale v.2) :=
    Subtype.ext (funext (coord f v))
  rw [h,dir_sum,dir_scale,dir_scale,coord (f.dir e₁) v,coord (f.dir e₂) v]
  ring

private lemma rows :
    (T.L e₁).1 ^ 2 + (T.L e₂).1 ^ 2 = 1 ∧
    (T.L e₁).2 ^ 2 + (T.L e₂).2 ^ 2 = 1 ∧
    (T.L e₁).1 * (T.L e₁).2 + (T.L e₂).1 * (T.L e₂).2 = 0 := by
  have h (v : Plane) : (T.L v).1 ^ 2 + (T.L v).2 ^ 2 = v.1^2 + v.2^2 := by
    have he := congrArg (fun x : ℝ => x^2) (T.orth v 0)
    simp [sep, Real.sq_sqrt (show 0 ≤ (T.L v).1 ^ 2 + (T.L v).2 ^ 2 by positivity),
      Real.sq_sqrt (show 0 ≤ v.1 ^ 2 + v.2 ^ 2 by positivity)] at he
    exact he
  have h1 : (T.L e₁).1 ^ 2 + (T.L e₁).2 ^ 2 = 1 := by simpa [e₁] using h e₁
  have h2 : (T.L e₂).1 ^ 2 + (T.L e₂).2 ^ 2 = 1 := by simpa [e₂] using h e₂
  have h3 : (T.L e₁).1 * (T.L e₂).1 + (T.L e₁).2 * (T.L e₂).2 = 0 := by
    have hh := h (e₁+e₂)
    rw [map_add,Prod.fst_add,Prod.snd_add,Prod.fst_add,Prod.snd_add] at hh
    change _ = ((1:ℝ)+0)^2+(0+1)^2 at hh
    linear_combination (hh - h1 - h2) / 2
  have h4 : (T.L e₁).2 ^ 2 - (T.L e₂).1 ^ 2 = 0 := by
    linear_combination (T.L e₂).1 ^ 2 * h1 - (T.L e₁).2 ^ 2 * h2 +
      ((T.L e₁).2*(T.L e₂).2-(T.L e₁).1*(T.L e₂).1) * h3
  refine ⟨by linarith, by linarith,?_⟩
  linear_combination -((T.L e₂).1*(T.L e₂).2) * h1 - ((T.L e₁).1*(T.L e₁).2) * h2 +
    ((T.L e₁).2*(T.L e₂).1 + (T.L e₁).1*(T.L e₂).2)*h3

lemma pull_dir (f : Test) (v : Plane) : (T.pull f).dir v = T.pull (f.dir (T.L v)) := by
  refine Subtype.ext (funext fun x => ?_)
  have ht : HasFDerivAt T (T.L : Plane →L[ℝ] Plane) x :=
    T.L.hasFDerivAt.add_const T.v
  change fderiv ℝ (f.1 ∘ T) x v = fderiv ℝ f.1 (T x) (T.L v)
  rw [fderiv_comp x (f.diff _) ht.differentiableAt,ht.fderiv]
  rfl

lemma pull_lap (f : Test) : (T.pull f).lap = T.pull f.lap := by
  refine Subtype.ext (funext fun x => ?_)
  change (((T.pull f).dir e₁).dir e₁).1 x + (((T.pull f).dir e₂).dir e₂).1 x =
    ((f.dir e₁).dir e₁).1 (T x) + ((f.dir e₂).dir e₂).1 (T x)
  rw [pull_dir,pull_dir,pull_dir,pull_dir,pull_apply,pull_apply,diag f (T.L e₁),diag f (T.L e₂)]
  obtain ⟨h,k,l⟩ := T.rows
  linear_combination ((f.dir e₁).dir e₁).1 (T x)*h + ((f.dir e₂).dir e₂).1 (T x)*k +
    (((f.dir e₁).dir e₂).1 (T x) + ((f.dir e₂).dir e₁).1 (T x))*l

lemma pull_source (f : Test) (d : ℝ) : (T.pull f).source d = T.pull (f.source d) := by
  rw [source,pull_lap]
  rfl

lemma pull_residue (f : Test) (s : Bool) : residue (T.pull f) s = T.pullW (residue f s) := by
  rfl

lemma mass (d : ℝ) (f : Test) : sourceMass d (T.pull f) = sourceMass d f := by
  have h : energy d Set.univ (T.pull f) = energy d Set.univ f := by
    unfold energy
    rw [Measure.restrict_univ]
    congr 1
    rw [← T.vol_preserving.integral_comp T.homeo.measurableEmbedding
      (fun x => (fderiv ℝ f.1 x (1,0))^2 + (fderiv ℝ f.1 x (0,1))^2)]
    apply integral_congr_ae
    filter_upwards with x
    change (((T.pull f).dir e₁).1 x)^2 + (((T.pull f).dir e₂).1 x)^2 =
      ((f.dir e₁).1 (T x))^2 + ((f.dir e₂).1 (T x))^2
    rw [pull_dir, pull_dir,pull_apply,pull_apply,coord f (T.L e₁),coord f (T.L e₂)]
    obtain ⟨h,k,l⟩ := T.rows
    linear_combination ((f.dir e₁).1 (T x))^2 * h + ((f.dir e₂).1 (T x))^2 * k +
      (2*(f.dir e₁).1 (T x)*(f.dir e₂).1 (T x))*l
  rw [sourceMass,h]
  rfl

end Debye.Motion
