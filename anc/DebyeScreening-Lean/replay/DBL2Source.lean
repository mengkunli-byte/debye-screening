import DBLaplacian
import DBGridL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # The Hilbert-space bridge for the massless source density lemma -/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Debye.Test

abbrev L := Lp ℝ 2 (volume : Measure Plane)

lemma lp (f : Test) : MemLp f.1 2 :=
  (memLp_two_iff_integrable_sq f.2.1.continuous.aestronglyMeasurable).mpr f.integrable_sq

def vec (f : Test) : L := f.lp.toLp f.1
lemma vec_ae (f : Test) : (fun x => f.vec x) =ᵐ[volume] f.1 := f.lp.coeFn_toLp

lemma vec_plus (f g : Test) : (f.plus g).vec = f.vec + g.vec :=
  f.lp.toLp_add g.lp

lemma vec_scale (f : Test) (a : ℝ) : (f.scale a).vec = a • f.vec :=
  f.lp.toLp_const_smul a

lemma vec_inner (f : Test) (h : L) :
    ⟪f.vec,h⟫ = ∫ x, h x * f.1 x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.vec_ae] with x hx
  rw [hx,Real.inner_apply,mul_comm]

lemma norm_sq (f : Test) : ‖f.vec‖^2 = f.mass := by
  rw [← real_inner_self_eq_norm_sq,vec_inner]
  refine integral_congr_ae ?_
  filter_upwards [f.vec_ae] with x hx
  rw [hx,sq]

lemma mass_flip (f : Test) (t : Plane) : (f.flipAt t).mass = f.mass :=
  integral_sub_left_eq_self (fun x => (f.1 x)^2) volume t

lemma norm_flip (f : Test) (t : Plane) : ‖(f.flipAt t).vec‖ = ‖f.vec‖ := by
  have hs : ‖(f.flipAt t).vec‖^2 = ‖f.vec‖^2 := by
    rw [norm_sq,norm_sq,mass_flip]
  nlinarith [norm_nonneg (f.flipAt t).vec,norm_nonneg f.vec]

def lapSpace : Submodule ℝ L where
  carrier := Set.range (fun f : Test => f.lap.vec)
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    have he : (f.plus g).lap = f.lap.plus g.lap :=
      Subtype.ext (funext (lap_add _ _))
    exact ⟨f.plus g, by dsimp only; rw [he,vec_plus]⟩
  smul_mem' := by
    rintro a _ ⟨f,rfl⟩
    have he : (f.scale a).lap = f.lap.scale a :=
      Subtype.ext (funext (lap_smul _ _))
    exact ⟨f.scale a, by dsimp only; rw [he,vec_scale]⟩
  zero_mem' := by
    let f : Test := ⟨0,contDiff_const,HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)⟩
    have he : (f.scale 0).lap = f.lap.scale 0 :=
      Subtype.ext (funext (lap_smul _ _))
    exact ⟨f.scale 0, by dsimp only; rw [he,vec_scale,zero_smul]⟩

lemma annihilates {h : L} (hh : h ∈ lapSpaceᗮ) (f : Test) :
    (∫ x, h x * f.lap.1 x) = 0 := by
  rw [← vec_inner]
  exact (Submodule.mem_orthogonal _ _).mp hh _ ⟨f,rfl⟩

end Debye.Test
