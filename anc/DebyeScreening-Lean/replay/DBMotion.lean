import DBFinite
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Debye

/-- A planar rigid motion. The box coordinates are a product (max norm),
so we obtain its Euclidean structure using complex coordinates. -/
structure Motion where
  L : Plane ≃L[ℝ] Plane
  v : Plane
  orth : ∀ x y, sep (L x) (L y) = sep x y
  vol : MeasurePreserving L volume volume

namespace Motion
instance : CoeFun Motion (fun _ => Plane → Plane) := ⟨fun T x => T.L x + T.v⟩

lemma dist_complex (x y : Plane) :
    dist (Complex.equivRealProdCLM.symm x) (Complex.equivRealProdCLM.symm y) = sep x y :=
  Complex.dist_eq_re_im _ _

lemma rigid (T : Plane → Plane) (hs : Function.Surjective T)
    (hd : ∀ x y, sep (T x) (T y) = sep x y) : ∃ A : Motion, ∀ x, A x = T x := by
  let C := Complex.equivRealProdCLM
  let F : ℂ → ℂ := fun x => C.symm (T (C x))
  have hf : Isometry F := by
    refine isometry_iff_dist_eq.mpr fun x y => ?_
    rw [show dist (F x) (F y) = sep (T (C x)) (T (C y)) from dist_complex _ _,hd,← dist_complex]
    exact congrArg₂ dist (C.symm_apply_apply x) (C.symm_apply_apply y)
  have ho : Function.Surjective F := C.symm.surjective.comp (hs.comp C.surjective)
  let A := (IsometryEquiv.mk (Equiv.ofBijective F ⟨hf.injective,ho⟩) hf)
  let L := C.symm.trans (A.toRealLinearIsometryEquiv.toContinuousLinearEquiv.trans C)
  have he (x : Plane) : L x = T x - T 0 := by
    change C (A.toRealLinearIsometryEquiv (C.symm x)) = _
    rw [A.toRealLinearIsometryEquiv_apply]
    change C (F (C.symm x) - F 0) = _
    simp [F]
  have hm : MeasurePreserving C volume volume := Complex.volume_preserving_equiv_real_prod
  have hm' : MeasurePreserving C.symm volume volume :=
    MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod
  refine ⟨⟨L,T 0,?_, hm.comp (A.toRealLinearIsometryEquiv.measurePreserving.comp hm')⟩,?_⟩
  · intro x y
    rw [← dist_complex,← dist_complex x y]
    change dist (C.symm (L x)) (C.symm (L y)) = dist (C.symm x) (C.symm y)
    simp [L]
    exact A.isometry.dist_eq _ _
  · intro x
    change L x + T 0 = _
    simp [he]

variable (T : Motion)
def homeo : Plane ≃ₜ Plane := T.L.toHomeomorph.trans (Homeomorph.addRight T.v)

lemma vol_preserving : MeasurePreserving T volume volume :=
  by
    have : (volume : Measure Plane).IsAddRightInvariant := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      infer_instance
    exact (measurePreserving_add_right volume T.v).comp T.vol

lemma sep_eq (x y : Plane) : sep (T x) (T y) = sep x y := by
  rw [← T.orth x y]
  simp [sep]

def pullW (w : Weight) : Weight where
  toFun x := w (T x)
  bdd := let ⟨c,h⟩ := w.bdd; ⟨c,fun x => h (T x)⟩
  meas := w.meas.comp T.vol_preserving.measurable
  compact := w.compact.comp_homeomorph T.homeo

def pull (f : Test) : Test :=
  ⟨fun x => f.1 (T x), f.2.1.comp (T.L.contDiff.add contDiff_const),
    f.2.2.comp_homeomorph T.homeo⟩

lemma pull_apply (f : Test) (x : Plane) : (T.pull f).1 x = f.1 (T x) := rfl
lemma pullW_apply (f : Weight) (x : Plane) : T.pullW f x = f (T x) := rfl

end Motion
end Debye
