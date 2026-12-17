import DBProbe
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Actual Cameron–Martin tests

The two derivatives use the unit coordinate vectors, independent of the
product norm used for square boxes. Every integration-by-parts assertion
uses a compactly supported smooth factor; it holds even in the massless
Neumann case, where the other factor need not vanish at the wall. -/

open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Debye.Test

abbrev e₁ : Plane := (1,0)
abbrev e₂ : Plane := (0,1)

def dir (f : Test) (v : Plane) : Test :=
  ⟨fun x => fderiv ℝ f.1 x v,
    (f.2.1.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const,
    f.2.2.fderiv_apply ℝ v⟩

def scale (f : Test) (a : ℝ) : Test :=
  ⟨fun x => a*f.1 x, contDiff_const.mul f.2.1, f.2.2.mul_left⟩

def plus (f g : Test) : Test :=
  ⟨fun x => f.1 x + g.1 x, f.2.1.add g.2.1, f.2.2.add g.2.2⟩

def flipAt (f : Test) (t : Plane) : Test :=
  ⟨fun x => f.1 (t-x), f.2.1.comp (contDiff_const.sub contDiff_id),
    f.2.2.comp_homeomorph (Homeomorph.subLeft t)⟩

def lap (f : Test) : Test := ((f.dir e₁).dir e₁).plus ((f.dir e₂).dir e₂)
def source (f : Test) (d : ℝ) : Test := f.lap.scale (-stiffness d)

lemma diff (f : Test) : Differentiable ℝ f.1 := f.2.1.differentiable (by simp)
lemma integrable (f : Test) : Integrable f.1 :=
  f.2.1.continuous.integrable_of_hasCompactSupport f.2.2

lemma int_mul (f : Test) (u : Plane → ℝ) (hu : Continuous u) :
    Integrable (fun x => f.1 x * u x) :=
  (f.2.1.continuous.mul hu).integrable_of_hasCompactSupport f.2.2.mul_right

lemma ts_dir (f : Test) (v : Plane) : tsupport (f.dir v).1 ⊆ tsupport f.1 :=
  tsupport_fderiv_apply_subset ℝ v

lemma ts_scale (f : Test) (a : ℝ) : tsupport (f.scale a).1 ⊆ tsupport f.1 :=
  tsupport_comp_subset (g:=fun x : ℝ => a*x) (mul_zero _) _

lemma ts_plus (f g : Test) :
    tsupport (f.plus g).1 ⊆ tsupport f.1 ∪ tsupport g.1 := by
  rw [tsupport]
  refine closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro x hx
  by_cases h : f.1 x = 0
  · exact Or.inr <| subset_tsupport _ (show g.1 x ≠ 0 from fun hz =>
      hx (by change f.1 x+g.1 x = 0; rw [h,hz,add_zero]))
  · exact Or.inl (subset_tsupport _ h)

lemma ts_source (f : Test) (d : ℝ) : tsupport (f.source d).1 ⊆ tsupport f.1 := by
  refine (ts_scale _ _).trans <| (ts_plus _ _).trans <| Set.union_subset ?_ ?_
  · exact (ts_dir _ _).trans (ts_dir _ _)
  · exact (ts_dir _ _).trans (ts_dir _ _)

lemma dir_scale (f : Test) (a : ℝ) (v : Plane) (x : Plane) :
    ((f.scale a).dir v).1 x = a * (f.dir v).1 x := by
  change fderiv ℝ (fun y => a * f.1 y) x v = a * fderiv ℝ f.1 x v
  rw [fderiv_const_mul (f.diff x)]
  rfl

lemma dir_sum (f g : Test) (v : Plane) (x : Plane) :
    ((f.plus g).dir v).1 x = (f.dir v).1 x + (g.dir v).1 x := by
  change fderiv ℝ (fun y => f.1 y + g.1 y) x v = _
  rw [fderiv_fun_add (f.diff x) (g.diff x)]
  rfl

lemma dir_flip (f : Test) (t v x : Plane) :
    ((f.flipAt t).dir v).1 x = -(f.dir v).1 (t-x) := by
  change fderiv ℝ (f.1 ∘ fun y => t-y) x v = _
  rw [fderiv_comp x (f.diff _) (show DifferentiableAt ℝ (fun y => t-y) x from (differentiableAt_const t).sub differentiableAt_id)]
  rw [show fderiv ℝ (fun y => t-y) x = -fderiv ℝ id x from
    fderiv_const_sub (f:=id) (x:=x) t]
  simp [dir]

lemma lap_flip (f : Test) (t x : Plane) :
    ((f.flipAt t).lap).1 x = f.lap.1 (t-x) := by
  have h (v : Plane) : (f.flipAt t).dir v = ((f.dir v).flipAt t).scale (-1) :=
    Subtype.ext <| funext fun y => by rw [dir_flip]; simp [scale,flipAt]
  change (((f.flipAt t).dir e₁).dir e₁).1 x + (((f.flipAt t).dir e₂).dir e₂).1 x = _
  rw [h,h,dir_scale,dir_scale,dir_flip,dir_flip]
  simp [lap,plus]

lemma lap_add (f g : Test) (x : Plane) :
    (f.plus g).lap.1 x = f.lap.1 x + g.lap.1 x := by
  have h (v : Plane) : (f.plus g).dir v = (f.dir v).plus (g.dir v) :=
    Subtype.ext <| funext (dir_sum _ _ _)
  change (((f.plus g).dir e₁).dir e₁).1 x + (((f.plus g).dir e₂).dir e₂).1 x = _
  rw [h,h,dir_sum,dir_sum]
  simp only [lap,plus]
  ring

lemma lap_smul (f : Test) (a : ℝ) (x : Plane) :
    (f.scale a).lap.1 x = a * f.lap.1 x := by
  have h (v : Plane) : (f.scale a).dir v = (f.dir v).scale a :=
    Subtype.ext <| funext (dir_scale _ _ _)
  change (((f.scale a).dir e₁).dir e₁).1 x + (((f.scale a).dir e₂).dir e₂).1 x = _
  rw [h,h,dir_scale,dir_scale]
  exact (mul_add _ _ _).symm

instance : (volume : Measure Plane).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

lemma by_parts (f g : Test) (v : Plane) :
    (∫ x, f.1 x * (g.dir v).1 x) = - ∫ x, (f.dir v).1 x * g.1 x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f:=f.1) (g:=g.1) (v:=v)
    ((f.dir v).int_mul _ g.2.1.continuous) (f.int_mul _ (g.dir v).2.1.continuous)
    (f.int_mul _ g.2.1.continuous) (fun x _ => f.diff x) (fun x _ => g.diff x)

lemma dir_neutral (f : Test) (v : Plane) : neutral (f.dir v) := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f:=f.1) (g:=fun _ => (1:ℝ)) (v:=v) (μ:=volume)
    (f.dir v |>.int_mul _ continuous_const)
    (f.int_mul _ (by simp; exact continuous_const))
    (f.int_mul _ continuous_const) (fun x _ => f.diff x) (fun _ _ => differentiableAt_const _)
  simpa [neutral,dir,eq_comm] using h

lemma source_neutral (f : Test) (d : ℝ) : neutral (f.source d) := by
  change (∫ x, -stiffness d * ((((f.dir e₁).dir e₁).1 x) + (((f.dir e₂).dir e₂).1 x))) = 0
  have hx := dir_neutral (f.dir e₁) e₁
  have hy := dir_neutral (f.dir e₂) e₂
  unfold neutral at hx hy
  rw [integral_const_mul, integral_add (integrable _) (integrable _),hx,hy,add_zero,mul_zero]

end Debye.Test
