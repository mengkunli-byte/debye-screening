import DBAngleCollar
import DBUvVolume

/-! Angular comparisons use two successive tilts so that negative local
insertions are legitimate without any appeal to analytic continuation. -/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Debye.Angular
open Grid
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
    {V : Ω → Weight → ℂ} {Q : Square} {b : Wall} {d ε : ℝ}
    {k : ℕ} {w : Fin k → Weight}

structure Drive where
  z : ℝ
  u : Weight
  r : ℝ
  v : Weight
  hu : Marks.Positive u
  hv : Marks.Positive v

namespace Drive
variable (P : Drive)

def single (z : ℝ) {u : Weight} (hu : Marks.Positive u) : Drive := ⟨z,u,0,u,hu,hu⟩

lemma win (Q : Square) : Marks.Positive Q.window := by
  intro y
  by_cases h : y ∈ Q.inside <;> simp [Square.window,h]

def full (Q : Square) (z : ℝ) := single z (win Q)

def run (ρ : Law) := (ρ.tilted (perturbVertex P.z P.u)).tilted (perturbVertex P.r P.v)

lemma run_single (ρ : Law) (z : ℝ) {u : Weight} (hu : Marks.Positive u) :
    (single z hu).run ρ = ρ.tilted (perturbVertex z u) := by
  have h : perturbVertex 0 u = 0 := by ext; simp [perturbVertex]
  simp [run,single,h]

def signal (y : Plane) : ℝ := P.z*(P.u y).re + P.r*(P.v y).re

def scaled (d ε : ℝ) (y : Plane) := ε^(-d)*P.signal y

lemma profile : Profile P.signal := by
  constructor
  · exact (measurable_const.mul (Complex.continuous_re.measurable.comp P.u.meas)).add
      (measurable_const.mul (Complex.continuous_re.measurable.comp P.v.meas))
  obtain ⟨C,hC⟩ := P.u.bdd
  obtain ⟨B,hB⟩ := P.v.bdd
  refine ⟨|P.z| * C + |P.r| * B,fun y => ?_⟩
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hC _)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hB _)) (abs_nonneg _))

lemma prof (d ε : ℝ) : Profile (P.scaled d ε) := by
  obtain ⟨M,hM⟩ := P.profile.bdd
  refine ⟨measurable_const.mul P.profile.meas,|ε^(-d)| * M,fun y => ?_⟩
  exact (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _))

lemma regular (hg : GaussianBox b Q d μ X) (he : 0 < ε)
    {w : Weight} (hw : Marks.Positive w) (x : Ω) :
    (regularized Q d ε w (X x)).re =
      ε^(-d) * ∫ y in Q.core ε,(w y).re * Real.cos (X x (.circle y ε)) := by
  let f (y : Plane) := w y * phase (X x (.circle y ε))
  have hr : IntegrableOn f (Q.core ε) := by
    apply (w.bound_core Q ε).norm.mono'
    · exact (w.meas.mul ((show Continuous phase by unfold phase;fun_prop).measurable.comp
        ((hg.2.2.1 ε he).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
    exact ae_of_all _ fun y => by simp [f, Grid.phase_norm]
  rw [regularized,Complex.smul_re,smul_eq_mul,
    show (∫ y in Q.core ε,f y).re = ∫ y in Q.core ε,(f y).re from (integral_re hr).symm]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp [f,phase,Complex.mul_re,(hw y).1,Complex.exp_re]

lemma act_eq (hg : GaussianBox b Q d μ X) (he : 0 < ε) :
    (perturbVertex P.z P.u + perturbVertex P.r P.v) ∘ (cut Q d ε ∘ X) =
      potential (Q.core ε) ε (P.scaled d ε) X := by
  ext x
  let f (w : Weight) (y : Plane) := (w y).re * Real.cos (X x (.circle y ε))
  have hi (w : Weight) : IntegrableOn (f w) (Q.core ε) := by
    refine (w.bound_core Q ε).norm.mono' ((Complex.continuous_re.measurable.comp w.meas).mul
      ((hg.2.2.1 ε he).comp (measurable_const.prodMk measurable_id)).cos).aestronglyMeasurable ?_
    filter_upwards with y
    simp only [f,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Complex.abs_re_le_norm _)
  have heq (y : Plane) : P.scaled d ε y * Real.cos (X x (.circle y ε)) =
      ε^(-d) * (P.z * f P.u y + P.r * f P.v y) := by unfold scaled signal f;ring
  simp only [Function.comp_apply,Pi.add_apply,perturbVertex,cut,regular hg he P.hu,
    regular hg he P.hv,potential,heq,integral_const_mul]
  rw [integral_add ((hi P.u).const_mul P.z) ((hi P.v).const_mul P.r),
    integral_const_mul,integral_const_mul]
  unfold f
  ring

lemma prob {ρ : Law} [IsProbabilityMeasure ρ] (h : HasVertexExp ρ) :
    IsProbabilityMeasure (P.run ρ) := by
  have := isProbabilityMeasure_tilted (h.int_exp P.z P.u)
  exact isProbabilityMeasure_tilted ((h.tilt P.z P.u).int_exp P.r P.v)

lemma exp {ρ : Law} [IsProbabilityMeasure ρ] (h : HasVertexExp ρ) :
    HasVertexExp (P.run ρ) := by
  have := isProbabilityMeasure_tilted (h.int_exp P.z P.u)
  exact (h.tilt P.z P.u).tilt P.r P.v

lemma cut_eq (hg : GaussianBox b Q d μ X) (he : 0 < ε) :
    P.run (cutLaw Q d ε μ X) =
      (μ.tilted (potential (Q.core ε) ε (P.scaled d ε) X)).map (cut Q d ε ∘ X) := by
  rw [run,tilted_tilted ((hg.cut_exp he).int_exp P.z P.u),
    cutLaw,tilted_map_eq _ (hg.cut_meas he) ((perturbVertex_meas ..).add (perturbVertex_meas ..)),
    P.act_eq hg he]

lemma converge (hg : GaussianBox b Q d μ X) (hv : VertexLimit Q d μ X V)
    (hd : 0 < d) (hd1 : d < 1) :
    Grid.MixedLimit atTop (fun i => P.run (cutLaw Q d (smallRadius i) μ X))
      (P.run (μ.map (rawSample X V))) ∧
    UniformVertexExp (fun i => P.run (cutLaw Q d (smallRadius i) μ X)) atTop := by
  have hn : ∀ i,IsProbabilityMeasure (cutLaw Q d (smallRadius i) μ X) :=
    fun i => hg.cut_prob (smallRadius_pos i)
  have := hg.raw_prob hv
  have hu := hg.cut_uniform hd hd1
  have h : Grid.MixedLimit atTop (fun i => cutLaw Q d (smallRadius i) μ X)
      (μ.map (rawSample X V)) :=
    fun c f s w => hg.mixed_cut hv hu _ _ c f s w (.inl rfl)
  have hx : UniformVertexExp (fun i => cutLaw Q d (smallRadius i) μ X) atTop := by
    intro w t ht
    obtain ⟨C,hC⟩ := hu w t ht
    exact ⟨C,smallRadius_tendsto.eventually hC⟩
  have hr := hg.raw_exp hv hd hd1
  have hw := fun i => hg.cut_exp (smallRadius_pos i)
  obtain ⟨ha,hb,hc⟩ := h.tilt P.z P.u hr hw hx
  have : ∀ i, IsProbabilityMeasure ((cutLaw Q d (smallRadius i) μ X).tilted
      (perturbVertex P.z P.u)) := fun i => isProbabilityMeasure_tilted ((hw i).int_exp ..)
  have := isProbabilityMeasure_tilted (hr.int_exp P.z P.u)
  obtain ⟨hm,_,hf⟩ := ha.tilt P.r P.v hb (fun i => (hw i).tilt P.z P.u) hc
  exact ⟨hm,hf⟩

end Drive
end Debye.Angular
