import DBAngleTilt

/-! Two-mode cutoff-to-vessel transfer. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Debye.Angular
open Grid
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
    {V : Ω → Weight → ℂ} {Q : Square} {b : Wall} {d ε : ℝ} {ρ : Law}
    {k : ℕ}

lemma expose (h : FiniteLaw d 0 b Q ρ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (X : Ω → Probe → ℝ) (V : Ω → Weight → ℂ),
      GaussianBox b Q d μ X ∧ VertexLimit Q d μ X V ∧ ρ = μ.map (rawSample X V) := by
  obtain ⟨Ω,m,μ,X,V,hg,hv,_,_,rfl⟩ := h
  have := hg.1
  have h0 : logTilt Q 0 V = 0 := by ext; simp [logTilt]
  exact ⟨Ω,m,μ,X,V,hg,hv,by rw [h0,tilted_zero]⟩

lemma pot_int (hg : GaussianBox b Q d μ X) (he : 0 < ε) {S : Set Plane}
    (hs : MeasurableSet S) (ht : S ⊆ Q.core ε) {a : Plane → ℝ} (ha : Profile a) :
    Integrable (fun x => Real.exp (potential S ε a X x)) μ := by
  have := hg.1
  have := Q.core_finite ε
  have hi := (gated hg he hs ha).exp_int (m:=volume.restrict (Q.core ε)) (μ:=μ)
  simp_rw [shift_pressure hg he ha hs (meas Q ε) ht,Real.exp_add] at hi
  convert hi.div_const (Real.exp (∫ y in Q.core ε \ S,a y)) using 1
  ext x
  rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

lemma mean_re [IsProbabilityMeasure ρ] (h : HasVertexExp ρ) (s : Fin k → Bool)
    (w : Fin k → Weight) :
    Marks.mean s w ρ = (∫ a,vertexProd s w a ∂ρ).re := integral_re (h.moment s w)

lemma marks_meas (s : Fin k → Bool) (w : Fin k → Weight) : Measurable (Marks.obs s w) := by
  apply Complex.continuous_re.measurable.comp
  exact Finset.measurable_prod _ fun i _ => signed_meas
    ((measurable_pi_apply (w i)).comp measurable_snd) _

def cosine (f : Test) (a : Sample) := Real.cos (a.1 f)

lemma cosine_re (ρ : Law) [IsProbabilityMeasure ρ] (f : Test) :
    (∫ a,cosine f a ∂ρ) = (∫ a,phase (a.1 f) ∂ρ).re := by
  have h : Integrable (fun a : Sample => phase (a.1 f)) ρ := by
    apply (integrable_const (1:ℝ)).mono'
      (((show Continuous phase by unfold phase;fun_prop).measurable.comp
        (measurable_eval f)).aestronglyMeasurable)
    exact ae_of_all _ fun a => (phase_norm _).le
  have hi : (∫ a,(phase (a.1 f)).re ∂ρ) = (∫ a,phase (a.1 f) ∂ρ).re := integral_re h
  simpa [phase,Complex.exp_re,cosine] using hi

namespace Drive
variable (P : Drive)

lemma pot (hg : GaussianBox b Q d μ X) (he : 0 < ε) :
    Integrable (fun x => Real.exp (potential (Q.core ε) ε (P.scaled d ε) X x)) μ :=
  pot_int hg he (meas ..) Set.Subset.rfl (P.prof ..)

lemma marks (hg : GaussianBox b Q d μ X) (hv : VertexLimit Q d μ X V)
    (hd : 0 < d) (hd1 : d < 1) (s : Fin k → Bool) (w : Fin k → Weight) :
    Tendsto (fun i => ∫ x, product Q d (smallRadius i) s w X x
      ∂μ.tilted (potential (Q.core (smallRadius i)) (smallRadius i) (P.scaled d (smallRadius i)) X))
      atTop (𝓝 (Marks.mean s w (P.run (μ.map (rawSample X V))))) := by
  have hn : ∀ i,IsProbabilityMeasure (cutLaw Q d (smallRadius i) μ X) :=
    fun i => hg.cut_prob (smallRadius_pos i)
  have := hg.raw_prob hv
  have := P.prob (hg.raw_exp hv hd hd1)
  rw [mean_re (P.exp (hg.raw_exp hv hd hd1)) s w]
  have h := (P.converge hg hv hd hd1).1 (m:=0) Fin.elim0 Fin.elim0 s w
  simp only [charMixed,probeMix,univ_eq_empty,sum_empty,phase_zero,one_mul] at h
  refine (Complex.continuous_re.continuousAt.tendsto.comp h).congr ?_
  intro i
  have := P.prob (hg.cut_exp (smallRadius_pos i))
  simp only [Function.comp_apply]
  rw [←mean_re (P.exp (hg.cut_exp (smallRadius_pos i))) s w, Marks.mean,
    P.cut_eq hg (smallRadius_pos i), integral_map (hg.cut_meas (smallRadius_pos i)).aemeasurable
    (marks_meas s w).aestronglyMeasurable]
  rfl

lemma cosines (hg : GaussianBox b Q d μ X) (hv : VertexLimit Q d μ X V)
    (hd : 0 < d) (hd1 : d < 1) (f : Test) :
    Tendsto (fun i => average μ
      (potential (Q.core (smallRadius i)) (smallRadius i) (P.scaled d (smallRadius i)) X)
      (cosRead (Frame.unit (.test f)) X)) atTop
      (𝓝 (∫ a,cosine f a ∂P.run (μ.map (rawSample X V)))) := by
  have hn : ∀ i,IsProbabilityMeasure (cutLaw Q d (smallRadius i) μ X) :=
    fun i => hg.cut_prob (smallRadius_pos i)
  have := hg.raw_prob hv
  have := P.prob (hg.raw_exp hv hd hd1)
  rw [cosine_re]
  have h := (P.converge hg hv hd hd1).1 (k:=0)
    (fun _ : Fin 1 => (1:ℝ)) (fun _ => f) Fin.elim0 Fin.elim0
  simp only [charMixed,probeMix,vertexProd,univ_eq_empty,prod_empty,mul_one,Fintype.sum_unique,
    one_mul,RealField] at h
  refine (Complex.continuous_re.continuousAt.tendsto.comp h).congr ?_
  intro i
  have := P.prob (hg.cut_exp (smallRadius_pos i))
  have hm : Measurable (cosine f) := (measurable_eval f).cos
  simp only [Function.comp_apply]
  rw [←cosine_re, P.cut_eq hg (smallRadius_pos i),
    integral_map (hg.cut_meas (smallRadius_pos i)).aemeasurable hm.aestronglyMeasurable,←tilt_eq]
  simp only [cosine,cosRead,cut,Function.comp_apply,Frame.unit_apply]

end Drive
end Debye.Angular
