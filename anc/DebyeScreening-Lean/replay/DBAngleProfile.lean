import DBAngleLimits
import DBNeutralBulk

/-! Monotonicity both in the wall condition and a nonconstant activity.
For neutral real phases the order is reversed on the angle deficit. -/
open MeasureTheory Filter Topology Finset Set
open scoped Classical
noncomputable section
namespace Debye
open Grid
namespace Angular
variable {d ε : ℝ} {b c : Wall} {Q : Square} {ρ τ : Law} {k : ℕ}

lemma Drive.compare (h : FiniteLaw d 0 b Q ρ 1) (j : FiniteLaw d 0 c Q τ 1)
    (hd : 0 < d) (hd1 : d < 1) (hbc : Cuts b Q c Q)
    {P U : Drive} (hp : ∀ y, |P.signal y| ≤ U.signal y)
    (s : Fin k → Bool) (w : Fin k → Weight) (hw : ∀ i, Marks.Positive (w i)) :
    Marks.mean s w (P.run ρ) ≤ Marks.mean s w (U.run τ) := by
  obtain ⟨Ω,m,μ,X,V,hg,hv,rfl⟩ := expose h
  obtain ⟨Ψ,n,ν,Y,W,hh,hy,rfl⟩ := expose j
  refine le_of_tendsto_of_tendsto (P.marks hg hv hd hd1 s w) (U.marks hh hy hd hd1 s w) ?_
  filter_upwards with i
  have he := smallRadius_pos i
  refine raw_mean_le hg hh he hw s Q (P.pot hg he) (U.pot hh he) fun y ht => ?_
  apply shared_order hg hh hd he hbc (packets_fits b c s he ht ht)
    (P.prof ..) (U.prof ..) _ Subset.rfl
  intro t
  rw [Drive.scaled,abs_mul,abs_of_pos (Real.rpow_pos_of_pos he _)]
  exact mul_le_mul_of_nonneg_left (hp t) (by positivity)

lemma deficit_cos (f : Test) (a : Sample) :
    deficit f a = 2 - 2 * cosine f a := by
  rw [deficit,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,phase_norm]
  simp [cosine,phase,Complex.exp_re]
  ring

lemma deficit_mean [IsProbabilityMeasure ρ] (f : Test) :
    (∫ a, deficit f a ∂ρ) = 2 - 2 * (∫ a,cosine f a ∂ρ) := by
  have hi : Integrable (cosine f) ρ :=
    (integrable_const (1:ℝ)).mono' (measurable_eval f).cos.aestronglyMeasurable
      (ae_of_all _ fun a => Real.abs_cos_le_one _)
  simp_rw [deficit_cos]
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul]

lemma Drive.neutral (h : FiniteLaw d 0 b Q ρ 1) (j : FiniteLaw d 0 c Q τ 1)
    (hd : 0 < d) (hd1 : d < 1) (hbc : Cuts b Q c Q)
    {P : Drive} (hp : ∀ y, 0 ≤ P.signal y) (f : Test) (hf : neutral f)
    (hs : tsupport f.1 ⊆ Q.inside) :
    (∫ a,deficit f a ∂P.run τ) ≤ ∫ a,deficit f a ∂P.run ρ := by
  have := h.normalized.2
  have := j.normalized.2
  have := P.prob (h.hasExp hd hd1)
  have := P.prob (j.hasExp hd hd1)
  rw [deficit_mean,deficit_mean]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  obtain ⟨Ω,m,μ,X,V,hg,hv,rfl⟩ := expose h
  obtain ⟨Ψ,n,ν,Y,W,hh,hy,rfl⟩ := expose j
  refine le_of_tendsto_of_tendsto (P.cosines hg hv hd hd1 f) (P.cosines hh hy hd hd1 f) ?_
  filter_upwards with i
  have he := smallRadius_pos i
  have hf₀ : (∫ x in Q.inside, f.1 x) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => image_eq_zero_of_notMem_tsupport (mt (@hs y) hy))]
    exact hf
  have fit : Fits b Q c Q (.unit (.test f)) (.unit (.test f)) 0 := by
    constructor <;> simp [compatible,Frame.linear,Probe.read,hf₀]
  exact increase hg hh hd he hbc fit (P.prof ..)
    (fun y => mul_nonneg (Real.rpow_nonneg he.le _) (hp y)) Subset.rfl

end Angular
open Angular

theorem FiniteLaw.profile_mono {d z : ℝ} {ρ : Law} {Q : Square}
    (h : FiniteLaw d 0 .P Q ρ 1) (hd : 0<d) (hd1 : d<1) (hz : 0<z)
    {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight) (hw : ∀ i, Marks.Positive (w i))
    {u v : Weight} (hu : Marks.Positive u) (hv : Marks.Positive v)
    (ho : ∀ x,(u x).re ≤ (v x).re) :
    (∫a,vertexProd s w a ∂ρ.tilted (perturbVertex z u)).re ≤
      (∫a,vertexProd s w a ∂ρ.tilted (perturbVertex z v)).re := by
  have := h.normalized.2
  have he := h.hasExp hd hd1
  have := isProbabilityMeasure_tilted (he.int_exp z u)
  have := isProbabilityMeasure_tilted (he.int_exp z v)
  rw [←mean_re (he.tilt z u),←mean_re (he.tilt z v),
    ←Drive.run_single ρ z hu,←Drive.run_single ρ z hv]
  refine Drive.compare h h hd hd1 (Cuts.refl ..) ?_ s w hw
  intro x
  simp only [Drive.single,Drive.signal,zero_mul,add_zero]
  rw [abs_of_nonneg (mul_nonneg hz.le (hu x).2)]
  exact mul_le_mul_of_nonneg_left (ho x) hz.le

end Debye
