import DBPlasmaSeq

/-! Transport the absolutely convergent complex series through the
actual exponential tilt and the full cylinder map. -/

open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Plasma

variable {d z Z : ℝ} {q : Square} {μ ν : Law}

lemma vertex_energy [IsProbabilityMeasure μ] (h : HasVertexExp μ) (hz : 0 < z)
    (q : Square) {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight) :
    Integrable (energyCost q z (vertexProd s w)) μ := by
  have hm : Measurable (energyCost q z (vertexProd s w)) :=
    (measurable_const.mul (absoluteMark_meas q.window)).exp.mul (measurable_vertexProd s w).norm
  refine (h.exp_pair w q.window zero_lt_one (show 0 < 2*z by positivity)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  dsimp only [energyCost]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul,Real.exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_right (vertexProd_abs s w a) (Real.exp_pos _).le

def DoubleTilt (μ : Law) (q : Square) (z : ℝ) (ν : Law) (Z : ℝ) : Prop :=
  ∀ (k : ℕ) (s : Fin k → Bool) (w : Fin k → Weight),
    DoubleSum μ q z (vertexProd s w) ((Z:ℂ) * ∫ a, vertexProd s w a ∂ν)

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
  {X : Ω → Probe → ℝ} {V : Ω → Weight → ℂ}

lemma doubleTilt_of_raw (hz : 0 < z) (hX : GaussianBox .P q d ρ X)
    (hV : VertexLimit q d ρ X V) (hint : Integrable (fun ω => Real.exp (logTilt q z V ω)) ρ)
    (h : HasVertexExp (ρ.map (rawSample X V))) :
    DoubleTilt (ρ.map (rawSample X V)) q z
      ((ρ.tilted (logTilt q z V)).map (rawSample X V))
      (∫ ω, Real.exp (logTilt q z V ω) ∂ρ) := by
  intro k s w
  have hp : IsProbabilityMeasure ρ := hX.1
  have mX : Measurable (fun a f => X a (.test f)) :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp hX.2.1
  have hm : Measurable (rawSample X V) := mX.prodMk hV.1
  have hp' : IsProbabilityMeasure (ρ.map (rawSample X V)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hp
  let F := vertexProd s w
  have hF : Measurable F := measurable_vertexProd _ _
  have hZ : (↑(∫ ω, Real.exp (logTilt q z V ω) ∂ρ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (integral_exp_pos hint).ne'
  have H := activity_expansion q F hz hF (vertex_energy h hz q s w)
  have he : Measurable (fun a : Sample => (Real.exp (z * (a.2 q.window).re) : ℂ) * F a) := by
    have hx : Measurable (fun a : Sample => a.2 q.window) :=
      (measurable_pi_apply _).comp measurable_snd
    exact (Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul (Complex.continuous_re.measurable.comp hx)).exp)).mul hF
  rw [integral_map hm.aemeasurable he.aestronglyMeasurable] at H
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable, integral_tilted, ← integral_const_mul]
  unfold DoubleSum
  convert H using 1
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only [rawSample, logTilt, F] at *
  rw [Complex.real_smul,Complex.ofReal_div]
  field_simp

lemma DoubleTilt.blank [IsProbabilityMeasure ν] (h : DoubleTilt μ q z ν Z) :
    DoubleSum μ q z (fun _ => 1) (↑Z) := by
  simpa [DoubleSum,vertexProd] using h 0 Fin.elim0 Fin.elim0

lemma DoubleTilt.single (h : DoubleTilt μ q z ν Z) (s : Bool) (w : Weight) :
    DoubleSum μ q z (Vertex w s) ((Z:ℂ) * ∫ a, Vertex w s a ∂ν) := by
  simpa [DoubleSum,vertexProd,Vertex] using h 1 (fun _ => s) (fun _ => w)

lemma DoubleTilt.double (h : DoubleTilt μ q z ν Z) (s t : Bool) (w u : Weight) :
    DoubleSum μ q z (fun a => Vertex w s a * Vertex u t a)
      ((Z:ℂ) * ∫ a, Vertex w s a * Vertex u t a ∂ν) := by
  let f : Fin 2 → Bool := fun i => if i = 0 then s else t
  let g : Fin 2 → Weight := fun i => if i = 0 then w else u
  simpa [DoubleSum,vertexProd,Vertex,Fin.prod_univ_two,f,g] using h 2 f g

end Debye.Plasma
