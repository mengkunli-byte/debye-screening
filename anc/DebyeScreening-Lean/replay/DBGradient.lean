import DBVariational
import DBLaplacian
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! The energy geometry used for the three continuum experiments. -/
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Debye.Energy

abbrev L (U : Set Plane) := Lp ℝ 2 (volume.restrict U)
abbrev H (U : Set Plane) := WithLp 2 (L U × L U)

lemma second (U : Set Plane) : SecondCountableTopology (H U) := by
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (L U) := by unfold L; infer_instance
  exact (WithLp.homeomorphProd 2 (L U) (L U)).secondCountableTopology

lemma test_lp (U : Set Plane) (f : Test) : MemLp f.1 2 (volume.restrict U) :=
  f.2.1.continuous.memLp_of_hasCompactSupport f.2.2

def component (U : Set Plane) (f : Test) : L U := (test_lp U f).toLp f.1
def vector (d : ℝ) (U : Set Plane) (f : Test) : H U :=
  Real.sqrt (stiffness d) • WithLp.toLp 2
    (component U (f.dir Test.e₁),component U (f.dir Test.e₂))

lemma component_norm (U : Set Plane) (f : Test) :
    ‖component U f‖^2 = ∫ x in U,(f.1 x)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(test_lp U f).coeFn_toLp] with x hx
  change component U f x = f.1 x at hx
  rw [hx,Real.inner_apply,sq]

lemma vector_norm {d : ℝ} (hd : 0 < d) (U : Set Plane) (f : Test) :
    ‖vector d U f‖^2 = energy d U f := by
  have hk : 0 ≤ stiffness d := by unfold stiffness; positivity
  rw [vector,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt hk,WithLp.prod_norm_sq_eq_of_L2]
  change stiffness d * (‖component U (f.dir Test.e₁)‖^2
    + ‖component U (f.dir Test.e₂)‖^2) = _
  rw [component_norm,component_norm,← integral_add
    (test_lp U (f.dir Test.e₁)).integrable_sq (test_lp U (f.dir Test.e₂)).integrable_sq]
  rfl

lemma component_mix (U : Set Plane) (u v g : Test) (r s : ℝ)
    (he : ∀ x, g.1 x = r * u.1 x + s * v.1 x) :
    component U g = r • component U u + s • component U v := by
  apply Lp.ext
  filter_upwards [(test_lp U g).coeFn_toLp,(test_lp U u).coeFn_toLp,
     (test_lp U v).coeFn_toLp, Lp.coeFn_smul r (component U u),
     Lp.coeFn_smul s (component U v),
     Lp.coeFn_add (r • component U u) (s • component U v)] with x hg hu hv hr hs hh
  change component U g x = _ at hg
  change component U u x = _ at hu
  change component U v x = _ at hv
  rw [hh,Pi.add_apply,hr,hs,Pi.smul_apply,Pi.smul_apply,hg,hu,hv]
  exact he _

lemma vector_mix (d : ℝ) (U : Set Plane) (u v : Test) (r s : ℝ) :
    vector d U ((u.scale r).plus (v.scale s)) =
      r • vector d U u + s • vector d U v := by
  have h (i : Plane) :
      component U (((u.scale r).plus (v.scale s)).dir i) =
        r • component U (u.dir i) + s • component U (v.dir i) :=
    component_mix _ _ _ _ _ _ (fun x => by rw [Test.dir_sum,Test.dir_scale,Test.dir_scale])
  unfold vector
  rw [h,h]
  rw [smul_comm r, smul_comm s,← smul_add,← WithLp.toLp_smul,
    ← WithLp.toLp_smul,← WithLp.toLp_add]
  rfl

abbrev Trial (b : Wall) (q : Square) := {u : Test // allowed b q u}
variable {b : Wall} {q : Square}
def comb (u v : Trial b q) (r s : ℝ) : Trial b q := by
  refine ⟨(u.1.scale r).plus (v.1.scale s), fun hb => ?_⟩
  exact (Test.ts_plus _ _).trans <| Set.union_subset
    ((Test.ts_scale _ _).trans (u.2 hb)) ((Test.ts_scale _ _).trans (v.2 hb))

instance (b : Wall) (q : Square) : Nonempty (Trial b q) := by
  let t : Test := ⟨0,contDiff_const,HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)⟩
  exact ⟨⟨t,fun _ => by simp [t]⟩⟩

def vec (b : Wall) (q : Square) (d : ℝ) (u : Trial b q) : H (energyRegion b q) :=
  vector d (energyRegion b q) u.1

lemma comb_vec (d : ℝ) (u v : Trial b q) (r s : ℝ) :
    vec b q d (comb u v r s) = r • vec b q d u + s • vec b q d v :=
  vector_mix d _ _ _ _ _

def eval (b : Wall) (q : Square) (p : Probe) (u : Trial b q) : ℝ :=
  p.read q (centerProbe b q u.1)

end Debye.Energy
