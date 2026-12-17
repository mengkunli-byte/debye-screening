import DBCircle

/-! # Exact one-circle insertion
Unlike a formal substitution of an integral into an arbitrary random
distribution, this calculation uses joint measurability only at finite
cutoff. Its input density is absolutely integrable. -/

open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Debye

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {b : Wall} {q : Square}
  {d ε : ℝ} {X : Ω → Probe → ℝ}

lemma signed_int (μ : Measure Ω) (f : Ω → ℂ) (s : Bool) :
    signed (∫ x, f x ∂μ) s = ∫ x, signed (f x) s ∂μ := by
  cases s
  · exact (integral_conj (𝕜:=ℂ) (μ:=μ) (f:=f)).symm
  · rfl

lemma signed_smul (x : ℝ) (z : ℂ) (s : Bool) :
    signed (x • z) s = x • signed z s := by
  cases s <;> simp [signed,Complex.real_smul]

lemma signed_norm (z : ℂ) (s : Bool) : ‖signed z s‖ = ‖z‖ := by cases s <;> simp [signed]

lemma signed_meas {f : Ω → ℂ} (hf : Measurable f) (s : Bool) :
    Measurable (fun x => signed (f x) s) := by
  cases s
  · exact continuous_star.measurable.comp hf
  · exact hf

lemma GaussianBox.insert_integral (hg : GaussianBox b q d μ X) (he : 0 < ε)
    {F : Ω → ℂ} (hF : Integrable F μ) (s : Bool) (w : Weight) :
    (∫ a, signed (regularized q d ε w (X a)) s * F a ∂μ) =
      ε ^ (-d) • ∫ y in q.core ε, signed (w y) s *
        ∫ a, phase (Grid.charge s * X a (.circle y ε)) * F a ∂μ := by
  have := hg.1
  have := q.core_finite ε
  let f := fun a y => signed (w y) s *
    (phase (Grid.charge s * X a (.circle y ε)) * F a)
  have hi : Integrable (Function.uncurry f) (μ.prod (volume.restrict (q.core ε))) := by
    have hm : Measurable (fun x : Ω × Plane =>
        phase (Grid.charge s * X x.1 (.circle x.2 ε))) :=
      (show Continuous phase by unfold phase; fun_prop).measurable.comp
        (measurable_const.mul (hg.2.2.1 ε he))
    apply (hF.norm.mul_prod (w.bound_core q ε).norm).mono'
    · exact ((signed_meas (w.meas.comp measurable_snd) s).aestronglyMeasurable.mul
        (hm.aestronglyMeasurable.mul (hF.comp_fst (ν:=volume.restrict (q.core ε))).1))
    · exact ae_of_all _ fun x => by
        simp only [Function.uncurry, f,norm_mul,signed_norm,Grid.phase_norm,one_mul]
        exact (mul_comm _ _).le
  have hf (a : Ω) : signed (regularized q d ε w (X a)) s * F a =
      ε ^ (-d) • ∫ y in q.core ε, f a y := by
    rw [regularized,signed_smul,signed_int,smul_mul_assoc,← integral_mul_const]
    simp only [Grid.signed_mul,Grid.signed_phase,mul_assoc,f]
  simp_rw [hf]
  rw [integral_smul, integral_integral_swap hi]
  simp only [f,integral_const_mul]

variable {n k : ℕ}
def circleSource (q : Square) (d ε : ℝ) (p : Fin n → Probe) (c : Fin n → ℝ)
    (s : Fin k → Bool) (w : Fin k → Weight) (x : Probe → ℝ) : ℂ :=
  phase (∑ i, c i * x (p i)) * vertexProd s w (cut q d ε x)

lemma GaussianBox.source_integrable (hg : GaussianBox b q d μ X) (he : 0 < ε)
    (p : Fin n → Probe) (c : Fin n → ℝ) (s : Fin k → Bool) (w : Fin k → Weight) :
    Integrable (fun a => circleSource q d ε p c s w (X a)) μ := by
  have := hg.cut_prob he
  have hi := (hg.cut_exp he).moment s w
  rw [cutLaw,integrable_map_measure (measurable_vertexProd s w).aestronglyMeasurable
    (hg.cut_meas he).aemeasurable] at hi
  have hm : Measurable (fun a => phase (∑ i, c i * X a (p i))) :=
    (show Continuous phase by unfold phase; fun_prop).measurable.comp
      (Finset.measurable_sum _ (fun i _ =>
        measurable_const.mul ((measurable_pi_apply (p i)).comp hg.2.1)))
  exact hi.norm.mono' (hm.aestronglyMeasurable.mul hi.1)
    (ae_of_all _ fun a => by simp only [circleSource,norm_mul,Grid.phase_norm,one_mul]; exact le_rfl)

lemma GaussianBox.circle_step (hg : GaussianBox b q d μ X) (he : 0 < ε)
    (p : Fin n → Probe) (c : Fin n → ℝ)
    (s : Fin (k+1) → Bool) (w : Fin (k+1) → Weight) :
    (∫ a, circleSource q d ε p c s w (X a) ∂μ) =
    ε ^ (-d) • ∫ y in q.core ε, signed (w 0 y) (s 0) *
      ∫ a, circleSource q d ε (Fin.cons (Probe.circle y ε) p)
        (Fin.cons (Grid.charge (s 0)) c) (Fin.tail s) (Fin.tail w) (X a) ∂μ := by
  have e := hg.insert_integral he (hg.source_integrable he p c (Fin.tail s) (Fin.tail w)) (s 0) (w 0)
  have e₁ (a : Ω) : circleSource q d ε p c s w (X a) =
      signed (regularized q d ε (w 0) (X a)) (s 0) *
        circleSource q d ε p c (Fin.tail s) (Fin.tail w) (X a) := by
    unfold circleSource vertexProd
    rw [Fin.prod_univ_succ, mul_left_comm]
    rfl
  have e₂ (y : Plane) (a : Ω) :
      circleSource q d ε (Fin.cons (Probe.circle y ε) p)
        (Fin.cons (Grid.charge (s 0)) c) (Fin.tail s) (Fin.tail w) (X a) =
      phase (Grid.charge (s 0) * X a (.circle y ε)) *
        circleSource q d ε p c (Fin.tail s) (Fin.tail w) (X a) := by
    unfold circleSource
    rw [Fin.sum_univ_succ,Grid.phase_add]
    simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc]
  simp_rw [e₁,e₂]
  exact e

end Debye
