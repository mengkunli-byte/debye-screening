import DBUvVolume
import DBMeshLimit
import DBLawUnique
import DBTiltJoint

/-! Fixed-vessel mixed and joint convergence, with partition functions.
The single constant renorm d works at every activity and with either
Dirichlet or free edges. -/
open MeasureTheory Filter Topology Real
noncomputable section
namespace Debye
open Grid
variable {d z : ℝ} {ν : Family} {Z : Partitions}

theorem finiteFamily.dirichlet_mesh (h : finiteFamily d z ν Z)
    (hd : 0 < d) (hd1 : d < 1) (q : Square) :
    Grid.MixedLimit atTop (dirichlet d z (renorm d) q) (ν .D q) ∧
    UniformVertexExp (dirichlet d z (renorm d) q) atTop ∧
    JointAlong atTop (dirichlet d z (renorm d) q) (ν .D q) .D ∧
    Tendsto (fun N => ∫ a, Real.exp (perturbVertex z (collar q).window a)
      ∂dirichlet d 0 (renorm d) q N) atTop (𝓝 (Z .D q)) := by
  obtain ⟨ρ,hr,_⟩ := (h .D q).raw
  obtain ⟨μ,T,hμ,he,hm,hu,ht⟩ := activate_dirichlet hd hr (hr.hasExp hd hd1)
    (hr.mesh_bare_D hd hd1) (dirichlet_bare_uniform q _ hd hd1) z
  obtain ⟨rfl,rfl⟩ := hμ.unique (h .D q)
  have := (h .D q).normalized.2
  have : ∀ N, IsProbabilityMeasure (dirichlet d z (renorm d) q N) :=
    dirichlet_prob hd z (renorm d) q
  refine ⟨@hm,hu,?_,ht⟩
  exact (Grid.MixedLimit.fourierInput hm .D).joint (dirichlet_has_exp hd _ _ _) he hu

theorem finiteFamily.neumann_mesh (h : finiteFamily d z ν Z)
    (hd : 0 < d) (hd1 : d < 1) (q : Square) :
    Grid.MixedLimit atTop (neumann d z (renorm d) q) (ν .N q) ∧
    UniformVertexExp (neumann d z (renorm d) q) atTop ∧
    JointAlong atTop (neumann d z (renorm d) q) (ν .N q) .N ∧
    Tendsto (fun N => ∫ a, Real.exp (perturbVertex z (collar q).window a)
      ∂neumann d 0 (renorm d) q N) atTop (𝓝 (Z .N q)) := by
  obtain ⟨ρ,hr,_⟩ := (h .N q).raw
  obtain ⟨μ,T,hμ,he,hm,hu,ht⟩ := activate_neumann hd hr (hr.hasExp hd hd1)
    (hr.mesh_bare_N hd hd1) (neumann_bare_uniform q _ hd hd1) z
  obtain ⟨rfl,rfl⟩ := hμ.unique (h .N q)
  have := (h .N q).normalized.2
  have : ∀ N, IsProbabilityMeasure (neumann d z (renorm d) q N) :=
    neumann_prob hd z (renorm d) q
  refine ⟨@hm,hu,?_,ht⟩
  exact (Grid.MixedLimit.fourierInput hm .N).joint (neumann_has_exp hd _ _ _) he hu

theorem finiteFamily.meshD (h : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1) :
    MeshD d z (renorm d) (ν .D) :=
  fun q => dirichlet_real_of_jointAlong (h.dirichlet_mesh hd hd1 q).2.2.1

end Debye

#print axioms Debye.finiteFamily.dirichlet_mesh
#print axioms Debye.finiteFamily.neumann_mesh
#print axioms Debye.finiteFamily.meshD
