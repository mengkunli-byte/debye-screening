import DBUvKernel
/-! # Exact multipoint Fubini identity on the continuum configuration space -/
open Filter Topology MeasureTheory Real Finset
noncomputable section
namespace Debye
open Grid Onsager Contour
variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Probe → ℝ} {b : Wall} {Q : Square} {d ε p q : ℝ}

def markedWeight (s : Fin k → Bool) (w : Fin k → Weight) (y : Fin k → Plane) :=
  ∏ i, signed (w i (y i)) (s i)

lemma markedWeight.measurable (s : Fin k → Bool) (w : Fin k → Weight) :
    Measurable (markedWeight s w) :=
  Finset.measurable_prod _ (fun i _ => signed_meas ((w i).meas.comp (measurable_pi_apply i)) (s i))

lemma markedWeight.bdd (s : Fin k → Bool) (w : Fin k → Weight) :
    ∃ C : ℝ, ∀ y, ‖markedWeight s w y‖ ≤ C := by
  choose B hB using fun i => (w i).bdd
  refine ⟨∏ i, B i,fun y => ?_⟩
  simp only [markedWeight,norm_prod,signed_norm]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hB _ _)

lemma vertex_cut (Q : Square) (d ε : ℝ) (x : Probe → ℝ)
    (s : Fin k → Bool) (w : Fin k → Weight) :
    vertexProd s w (cut Q d ε x) = (ε^(-d))^k •
      ∫ y, markedWeight s w y *
        phase (∑ i, Grid.charge (s i)*x (.circle (y i) ε)) ∂cores Q ε k := by
  have := Q.core_finite ε
  let f (i : Fin k) (z : Plane) := signed (w i z) (s i) *
    phase (Grid.charge (s i)*x (.circle z ε))
  have ht (i) :
      signed (regularized Q d ε (w i) x) (s i) =
      (ε^(-d)) • ∫ z in Q.core ε, f i z := by
    simp only [regularized,signed_smul,signed_int,Grid.signed_mul,signed_phase,f]
  have hu (y : Fin k → Plane) :
      markedWeight s w y * phase (∑ i, Grid.charge (s i)*x (.circle (y i) ε)) =
      ∏ i, f i (y i) := by
    rw [phase_sum]
    exact (prod_mul_distrib (s:=univ) (f:=fun i => signed (w i (y i)) (s i))
      (g:=fun i => phase (Grid.charge (s i)*x (.circle (y i) ε)))).symm
  simp_rw [hu]
  unfold cores
  rw [integral_fintype_prod_eq_prod f]
  simp only [vertexProd,cut,ht,Complex.real_smul,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,Complex.ofReal_pow]

theorem GaussianBox.circle_prod (hg : GaussianBox b Q d μ X) (he : 0 < ε)
    (s : Fin k → Bool) (w : Fin k → Weight) :
    (∫ a, vertexProd s w a ∂cutLaw Q d ε μ X) =
      ∫ y, markedWeight s w y * circleKernel μ X d ε s y ∂cores Q ε k := by
  have := hg.1
  have := cores_finite Q ε k
  let F (ω : Ω) (y : Fin k → Plane) := markedWeight s w y *
        phase (∑ i, Grid.charge (s i)*X ω (.circle (y i) ε))
  have hi : Integrable (Function.uncurry F) (μ.prod (cores Q ε k)) := by
    obtain ⟨C,hC⟩ := markedWeight.bdd s w
    refine (integrable_const C).mono'
      ((((markedWeight.measurable s w).comp measurable_snd).mul (hg.circ_meas he s)).aestronglyMeasurable)
      (ae_of_all _ (fun y => ?_))
    simp only [Function.uncurry,F,norm_mul,Grid.phase_norm,mul_one]
    exact hC _
  rw [cutLaw, integral_map (hg.cut_meas he).aemeasurable (measurable_vertexProd s w).aestronglyMeasurable]
  simp_rw [Function.comp_apply,vertex_cut]
  rw [integral_smul,integral_integral_swap hi]
  simp only [F,integral_const_mul,circleKernel,mul_smul_comm,integral_smul]
end Debye
