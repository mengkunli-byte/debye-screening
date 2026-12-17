import DBL2Source
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.Harmonic.Liouville

/-! A weakly harmonic Hilbert-space functional, tested at any smooth
mollifier, is a bounded harmonic function on the whole complex plane. -/
open MeasureTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Debye.Test

def shiftConv (h : L) (f : Test) : Plane → ℝ :=
  convolution h f.1 (ContinuousLinearMap.mul ℝ ℝ) volume

lemma conv_inner (h : L) (f : Test) (x : Plane) :
    shiftConv h f x = ⟪(f.flipAt x).vec,h⟫ := by
  rw [vec_inner,shiftConv,convolution_mul]
  rfl

lemma conv_dir (h : L) (f : Test) (x v : Plane) :
    fderiv ℝ (shiftConv h f) x v = shiftConv h (f.dir v) x := by
  have hc : ContDiff ℝ 1 f.1 := f.2.1.of_le (by simp)
  have ht := (Lp.memLp h).locallyIntegrable (by norm_num)
  unfold shiftConv
  rw [(f.2.2.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) ht hc x).fderiv,
    convolution_precompR_apply _ ht (f.2.2.fderiv ℝ) (hc.continuous_fderiv one_ne_zero)]
  rfl

def convC (h : L) (f : Test) : ℂ → ℝ :=
  shiftConv h f ∘ Complex.equivRealProdCLM

lemma conv_smooth (h : L) (f : Test) : ContDiff ℝ ∞ (convC h f) := by
  have ht := (Lp.memLp h).locallyIntegrable (by norm_num)
  exact (f.2.2.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) ht
    (n:=⊤) f.2.1).comp Complex.equivRealProdCLM.contDiff

lemma dc (h : L) (f : Test) (x v : ℂ) :
    fderiv ℝ (convC h f) x v = convC h (f.dir (Complex.equivRealProdCLM v)) x := by
  have ht := (Lp.memLp h).locallyIntegrable (by norm_num)
  have hd : Differentiable ℝ (shiftConv h f) :=
    (f.2.2.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) ht
      (n:=⊤) f.2.1).differentiable (by simp)
  unfold convC
  rw [fderiv_comp x (hd _) (Complex.equivRealProdCLM.differentiableAt),
    Complex.equivRealProdCLM.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply,conv_dir]
  rfl

lemma dc₂ (h : L) (f : Test) (x v : ℂ) :
    iteratedFDeriv ℝ 2 (convC h f) x ![v,v] =
    convC h ((f.dir (Complex.equivRealProdCLM v)).dir (Complex.equivRealProdCLM v)) x := by
  have hd := ((conv_smooth h f).fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
  have he := fderiv_clm_apply hd (differentiableAt_const (𝕜:=ℝ) (x:=x) v)
  rw [show (fun y => (fderiv ℝ (convC h f) y) v) =
      convC h (f.dir (Complex.equivRealProdCLM v)) from funext (fun y => dc h f y v)] at he
  rw [iteratedFDeriv_two_apply,← dc,he]
  simp

lemma conv_harmonic {h : L} (hh : h ∈ lapSpaceᗮ) (f : Test) :
    HarmonicOnNhd (convC h f) Set.univ := by
  intro x _
  refine ⟨((conv_smooth h f).of_le (by simp)).contDiffAt, Eventually.of_forall ?_⟩
  intro z
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [dc₂]
  let t := Complex.equivRealProdCLM z
  let a := (f.dir e₁).dir e₁
  let b := (f.dir e₂).dir e₂
  have hx : Complex.equivRealProdCLM 1 = e₁ := by simp [e₁]
  have hy : Complex.equivRealProdCLM Complex.I = e₂ := by simp [e₂]
  rw [hx,hy]
  change shiftConv h a t + shiftConv h b t = 0
  have hb : (f.flipAt t).lap = (a.flipAt t).plus (b.flipAt t) :=
    Subtype.ext <| funext (lap_flip f t)
  have hz := annihilates hh (f.flipAt t)
  rw [← vec_inner,hb,vec_plus,inner_add_left] at hz
  rw [conv_inner,conv_inner,hz]

theorem conv_constant {h : L} (hh : h ∈ lapSpaceᗮ) (f : Test) (t u : Plane) :
    ⟪(f.flipAt t).vec,h⟫ = ⟪(f.flipAt u).vec,h⟫ := by
  have hb : Bornology.IsBounded (Set.range (convC h f)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖f.vec‖ * ‖h‖,?_⟩
    rintro _ ⟨x,rfl⟩
    rw [convC,Function.comp_apply,conv_inner,← norm_flip f (Complex.equivRealProdCLM x)]
    exact norm_inner_le_norm _ _
  have hg := bounded_harmonic_on_complex_plane_is_constant _ (conv_harmonic hh f) hb
    (Complex.equivRealProdCLM.symm t) (Complex.equivRealProdCLM.symm u)
  simpa only [convC,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,conv_inner] using hg

end Debye.Test
