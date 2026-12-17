import DBSensorChannel
open ProbabilityTheory MeasureTheory Finset
noncomputable section
namespace Debye.Sensor
open Grid

variable {J : Type} [Fintype J]

theorem pi_decorate {X : Type} [MeasurableSpace X]
    (p : J → Measure X) [∀ j, IsProbabilityMeasure (p j)]
    (l : J → X → ℝ)
    (hm : ∀ j, Measurable (l j))
    (hl : ∀ j x, 0 ≤ l j x)
    (hb : ∀ j, ∃ C : ℝ, ∀ x, l j x ≤ C) :
    Measure.pi (fun j => (p j).withDensity (fun x => ENNReal.ofReal (l j x))) =
    (Measure.pi p).withDensity (fun y => ENNReal.ofReal (∏ j, l j (y j))) := by
  choose C hC using hb
  have hi (j : J) : Integrable (l j) (p j) :=
    (integrable_const (C j)).mono' (hm j).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hl j x)] using hC j x)
  have inst (j : J) : IsFiniteMeasure ((p j).withDensity (fun x => ENNReal.ofReal (l j x))) :=
    isFiniteMeasure_withDensity_ofReal (hi j).hasFiniteIntegral
  have hl' (y : J → X) : 0 ≤ ∏ j, l j (y j) :=
    Finset.prod_nonneg fun j _ => hl _ _
  have hi' : Integrable (fun y : J → X => ∏ j, l j (y j)) (Measure.pi p) := by
    refine (integrable_const (∏ j, C j)).mono' ?_ ?_
    · exact (Finset.measurable_prod _ fun j _ => (hm j).comp (measurable_pi_apply j)).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (hl' _)]
      exact Finset.prod_le_prod₀ (fun j _ => hl _ _) (fun j _ => hC _ _)
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ←ofReal_integral_eq_lintegral_ofReal hi'.integrableOn (ae_of_all _ hl'),
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod l,
    ENNReal.ofReal_prod_of_nonneg (fun j _ => integral_nonneg (hl j))]
  apply Finset.prod_congr rfl
  intro j _
  exact (ofReal_integral_eq_lintegral_ofReal (hi j).integrableOn (ae_of_all _ (hl j))).trans
    (withDensity_apply _ (hs j)).symm

variable {ι : Type} [Fintype ι]
    {μ : J → Measure (ι → ℝ)} [∀ j, IsProbabilityMeasure (μ j)]
    {A : J → Order.CovOp ι} {a : J → ι → ℝ} {D : ℝ}
    (g : ∀ j, Order.Centred (μ j) (A j))
    (h : ∀ j, Controlled (harmonic (μ j) (a j)) D)

def noiseVar (D : ℝ) := NNReal.mk (max 0 (4*D+8)) (le_max_left _ _)

def gaussPi (D : ℝ) (s : J → ℝ) : Measure (J → ℝ) :=
    Measure.pi (fun j => gaussianReal (s j) (noiseVar D))

instance gaussianPi_prob (D : ℝ) (s : J → ℝ) : IsProbabilityMeasure (gaussPi D s) := by
  unfold gaussPi
  infer_instance

def scan (z : J → Space ι) : J → ℂ := fun j => phase (read (z j))
def wrap (z : J → ℝ) : J → ℂ := fun j => phase (z j)

omit [Fintype ι] [Fintype J] in
lemma scan_cont : Continuous (scan (ι:=ι) (J:=J)) := by
  unfold scan phase read
  fun_prop

omit [Fintype J] in
lemma wrap_cont : Continuous (wrap (J:=J)) := by
  unfold wrap phase
  fun_prop

include h g
theorem array_identity (s : J → ℝ) :
  (Measure.pi (fun j => experiment (μ j) (a j) D (s j))).map scan =
  (gaussPi D s).map wrap := by
  have hl (j) : IsProbabilityMeasure (experiment (μ j) (a j) D (s j)) :=
    experiment_prob (g j) (h j) (s j)
  have hm : Measurable phase := by unfold phase; fun_prop
  rw [show scan = (fun z j => (phase ∘ read) (z j) : (J → Space ι) → J → ℂ) from rfl,
      Measure.pi_map_pi (f:=fun _ => phase ∘ read) (fun _ => (hm.comp read_cont.measurable).aemeasurable),
      gaussPi,show wrap = (fun z j => phase (z j) : (J → ℝ) → J → ℂ) from rfl,Measure.pi_map_pi (f:=fun _ => phase) (fun _ => hm.aemeasurable)]
  congr 1
  funext j
  rw [sensor_identity (g j) (h j),noiseVar]
  congr 2
  ext
  exact (max_eq_right (by have := (h j).nonneg; positivity)).symm

omit g in
lemma array_density (s : J → ℝ) :
    Measure.pi (fun j => experiment (μ j) (a j) D (s j)) =
      (Measure.pi (fun j => base (μ j))).withDensity
       (fun z => ENNReal.ofReal (∏ j, likelihood (μ j) (a j) D (s j) (z j))) := by
  apply pi_decorate _ _ (fun j => ((h j).lk_cont _).measurable)
    (fun j z => ((h j).lk_pos _ z).le)
  intro j
  refine ⟨Real.exp (∑ i, |a j i|)*(5/3)/harmonic (μ j) (a j) 0,?_⟩
  intro z
  apply div_le_div_of_nonneg_right _ ((h j).pos 0).le
  exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (amp _ _ _)))
    ((h j).range _).2 ((by norm_num : (0:ℝ) ≤ 1/3).trans ((h j).range _).1)
    (Real.exp_pos _).le

theorem array_risk (s : J → ℝ) (f : (J → ℂ) → ℝ) (hf : Measurable f) :
    (∫ z, (∏ j, likelihood (μ j) (a j) D (s j) (z j)) * f (scan z)
        ∂Measure.pi (fun j => base (μ j))) =
    ∫ x, f (wrap x) ∂gaussPi D s := by
  have hm : Measurable (fun z : J → Space ι => ∏ j, likelihood (μ j) (a j) D (s j) (z j)) :=
    Finset.measurable_prod _ fun j _ => ((h j).lk_cont (s j)).measurable.comp (measurable_pi_apply j)
  have he := array_identity g h s
  rw [array_density h] at he
  rw [← integral_map wrap_cont.measurable.aemeasurable hf.aestronglyMeasurable, ← he,
     integral_map scan_cont.measurable.aemeasurable hf.aestronglyMeasurable,
     integral_withDensity_eq_integral_toReal_smul
       hm.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => ((h j).lk_pos _ _).le),smul_eq_mul]

end Debye.Sensor

