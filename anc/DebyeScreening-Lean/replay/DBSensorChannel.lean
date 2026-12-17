import DBSensorUnique

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Debye.Sensor
open Grid

variable {ι : Type} [Fintype ι] {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    {A : Order.CovOp ι} {a : ι → ℝ} {D : ℝ}

abbrev Space (ι : Type) := ((ι → ℝ) × ℝ) × ℝ

def base (μ : Measure (ι → ℝ)) : Measure (Space ι) :=
    (μ.prod angleLaw).prod angleLaw

instance base_prob : IsProbabilityMeasure (base μ) := by unfold base; infer_instance

def likelihood (μ : Measure (ι → ℝ)) (a : ι → ℝ) (D s : ℝ) (z : Space ι) :=
    Real.exp (signal a z.1.1 (s+z.1.2)) *
      density (attenuation (harmonic μ a) D) z.2 / harmonic μ a 0

def experiment (μ : Measure (ι → ℝ)) (a : ι → ℝ) (D s : ℝ) :=
    (base μ).withDensity (fun z => ENNReal.ofReal (likelihood μ a D s z))

def read (z : Space ι) := z.2 - z.1.2

omit [Fintype ι] in
lemma read_cont : Continuous (read (ι:=ι)) := by unfold read; fun_prop

variable (g : Order.Centred μ A) (h : Controlled (Debye.Sensor.harmonic μ a) D)
include h

omit [IsProbabilityMeasure μ] in
lemma Controlled.lk_cont (s : ℝ) : Continuous (likelihood μ a D s) := by
  have H := h.continuous
  unfold likelihood signal
  fun_prop

omit [IsProbabilityMeasure μ] in
lemma Controlled.lk_pos (s : ℝ) (z : Space ι) : 0 < likelihood μ a D s z :=
  div_pos (mul_pos (Real.exp_pos _) ((by norm_num : (0:ℝ)<1/3).trans_le
    (h.range _).1)) (h.pos 0)

omit [IsProbabilityMeasure μ] in
lemma Controlled.experiment_int (s : ℝ) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Space ι → E) :
    (∫ z, f z ∂experiment μ a D s) =
      ∫ z, likelihood μ a D s z • f z ∂base μ := by
  rw [experiment,integral_withDensity_eq_integral_toReal_smul
    (h.lk_cont s).measurable.ennreal_ofReal (by simp)]
  simp_rw [ENNReal.toReal_ofReal (h.lk_pos s _).le]

omit h in
private lemma sim_int (s : ℝ) (k : ℕ) :
    Integrable (fun z : (ι → ℝ) × ℝ =>
      (Real.exp (signal a z.1 (s+z.2)):ℂ) * phase (-(k:ℝ)*z.2))
      (μ.prod angleLaw) := by
  refine (integrable_const (Real.exp (∑ i, |a i|))).mono'
    (Continuous.aestronglyMeasurable (by unfold signal phase; fun_prop)) ?_
  filter_upwards with z
  rw [norm_mul,phi_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact (le_abs_self _).trans (amp _ _ _)

include g

lemma channel_moment (s : ℝ) (k : ℕ) :
    (∫ z, phase (k * read z) ∂experiment μ a D s) = (damp D k : ℂ) * phase (k*s) := by
  let f (u : (ι → ℝ) × ℝ) :=
    (Real.exp (signal a u.1 (s+u.2)):ℂ) * phase (-(k:ℝ)*u.2)
  let r (t : ℝ) := (density (attenuation (harmonic μ a) D) t:ℂ)*phase (k*t)
  have mulId (z : Space ι) : likelihood μ a D s z • phase (k*read z) =
        (f z.1 * r z.2) / (harmonic μ a 0:ℂ) := by
    rw [Complex.real_smul,likelihood,Complex.ofReal_div,Complex.ofReal_mul]
    unfold read f r
    rw [show (k:ℝ)*(z.2-z.1.2) = -(k:ℝ)*z.1.2+k*z.2 by ring, ←phi_mul]
    ring
  rw [h.experiment_int]
  simp_rw [mulId]
  rw [base,integral_div,integral_prod_mul f r,integral_prod f (sim_int s k)]
  dsimp only [f,r]
  rw [shifted g,h.harmonic,attenuation,Complex.ofReal_mul,Complex.ofReal_div]
  have hn : (harmonic μ a 0:ℂ) ≠ 0 := by exact_mod_cast (h.pos 0).ne'
  have hk : (harmonic μ a k:ℂ) ≠ 0 := by exact_mod_cast (h.pos k).ne'
  field_simp

theorem experiment_prob (s : ℝ) : IsProbabilityMeasure (experiment μ a D s) := by
  have h1 := channel_moment g h s 0
  rw [isProbabilityMeasure_iff_real]
  apply Complex.ofReal_injective
  simpa [phase,damp,integral_const,Complex.real_smul] using h1

omit h g in
lemma phase_noise (s D : ℝ) (hd : 0 ≤ D) (k : ℕ) :
    (∫ t, phase ((k:ℝ)*t) ∂gaussianReal s (NNReal.mk (4*D+8) (by positivity))) =
        (damp D k : ℂ) * phase (k*s) := by
  have ht := charFun_gaussianReal (μ:=s) (v:=(NNReal.mk (4*D+8) (by positivity))) k
  rw [charFun_apply] at ht
  conv_rhs =>
    rw [damp,phase,Complex.ofReal_exp,←Complex.exp_add]
  simp only [Real.inner_apply,Complex.ofReal_mul] at ht
  unfold phase
  simp only [NNReal.coe_mk] at ht
  push_cast at ht ⊢
  simp_rw [show ∀ t : ℝ, Complex.I*((k:ℂ)*t) = (t:ℂ)*k*Complex.I from fun t => by ring]
  rw [ht]
  congr 1
  ring

/-- A random phase of the *actual* exponential cosine likelihood, with one
independent bounded debiasing density, has exactly a wrapped normal law.
No regularity of the estimator using that phase is required. -/
theorem sensor_identity (s : ℝ) :
    (experiment μ a D s).map (phase ∘ read) =
      (gaussianReal s (NNReal.mk (4*D+8) (by have := h.nonneg; positivity))).map phase := by
  have := experiment_prob g h s
  rw [←Measure.map_map (show Measurable phase by unfold phase; fun_prop) read_cont.measurable]
  apply phase_law
  intro k
  rw [phase_noise s D h.nonneg,integral_map read_cont.measurable.aemeasurable
    (by unfold phase; fun_prop)]
  exact channel_moment g h s k

end Debye.Sensor

