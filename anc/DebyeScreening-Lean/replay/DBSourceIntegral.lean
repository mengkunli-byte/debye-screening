import DBSourceWeight

/-! Fubini for the Cameron–Martin identity with a test source.
No complex change of variables on the configuration space is made. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye
open Contour Grid

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
  {Q : Square} {d ε : ℝ} {b : Wall} {f : Test} {k : ℕ}

lemma IntegerCharge.circles (s : Fin k → Bool) {y : Fin k → Plane}
    (he : 0 < ε) (hy : ∀ i, y i ∈ Q.core ε) :
    IntegerCharge Q (probes y ε) (fun i => charge (s i)) := by
  refine ⟨∑ i, if s i then 1 else -1,?_⟩
  rw [Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have hr : (probes y ε i).read Q 1 = 1 := by
    rw [probes,Probe.read,ite_eq_left ⟨he,hy i⟩]
    exact Real.circleAverage_const 1 _ _
  simp only [hr,mul_one,Grid.charge]
  split <;> norm_num

def sourceMass (d : ℝ) (f : Test) : ℂ := Real.exp (-energy d Set.univ f / 2)

def shiftKernel (μ : Measure Ω) (X : Ω → Probe → ℝ) (f : Test) (d ε : ℝ)
    (s : Fin k → Bool) (w : Fin k → Weight) (y : Fin k → Plane) : ℂ :=
  sourceMass d f * (markedWeight s w y * signal s (fun i => (probes y ε i).read Q f.1)
    * circleKernel μ X d ε s y)

theorem GaussianBox.lift_kernel (hg : GaussianBox b Q d μ X) (hd : 0 < d)
    (hf : tsupport f.1 ⊆ Q.inside) (he : 0 < ε)
    (s : Fin k → Bool) (w : Fin k → Weight) :
    Integrable (shiftKernel (Q:=Q) μ X f d ε s w) (cores Q ε k) ∧
    (∫ x, phase (RealField (f.source d) x) * vertexProd s w x ∂cutLaw Q d ε μ X) =
      ∫ y, shiftKernel (Q:=Q) μ X f d ε s w y ∂cores Q ε k := by
  have := hg.1
  have := cores_finite Q ε k
  let F (ω : Ω) (y : Fin k → Plane) := markedWeight s w y *
        phase (X ω (.test (f.source d))+∑ i, charge (s i)*X ω (.circle (y i) ε))
  let φ := fun ω => phase (X ω (.test (f.source d)))
  have hφ : Measurable φ := (show Continuous phase by unfold phase;fun_prop).measurable.comp
    ((measurable_pi_apply _).comp hg.2.1)
  have hi : Integrable (Function.uncurry F) (μ.prod (cores Q ε k)) := by
    obtain ⟨C,hC⟩ := markedWeight.bdd s w
    refine (integrable_const C).mono' ?_ (ae_of_all _ (fun y => ?_))
    · simp only [F,Grid.phase_add]
      exact (((markedWeight.measurable s w).comp measurable_snd).mul
        ((hφ.comp measurable_fst).mul (hg.circ_meas he s))).aestronglyMeasurable
    · simp only [Function.uncurry,F,norm_mul,Grid.phase_norm,mul_one]
      exact hC _
  have hv : (fun y => (ε^(-d))^k • ∫ ω, F ω y ∂μ) =ᵐ[cores Q ε k]
      shiftKernel (Q:=Q) μ X f d ε s w := by
    filter_upwards [ae_cores Q ε k] with y hy
    simp only [F,integral_const_mul]
    erw [hg.shift_source hd hf (probes y ε) (fun i => charge (s i))
      (IntegerCharge.circles s he hy)]
    simp only [shiftKernel,sourceMass,signal,circleKernel,probes,sub_eq_add_neg,
      Real.exp_add,Complex.ofReal_mul,Complex.real_smul]
    ring
  refine ⟨(hi.integral_prod_right.smul ((ε^(-d))^k)).congr hv,?_⟩
  have hm : Measurable (fun x => phase (RealField (f.source d) x) * vertexProd s w x) :=
    ((show Continuous phase by unfold phase;fun_prop).measurable.comp
      (measurable_eval _)).mul (measurable_vertexProd s w)
  rw [← integral_congr_ae hv,integral_smul,← integral_integral_swap hi, ← integral_smul,
    cutLaw,integral_map (hg.cut_meas he).aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  simp only [Function.comp_apply,vertex_cut]
  simp only [RealField,cut,F,Grid.phase_add,mul_smul_comm,
    ← integral_const_mul]
  apply congrArg ((ε^(-d))^k • ·)
  refine integral_congr_ae (ae_of_all _ (fun y => ?_))
  ring

end Debye
#print axioms Debye.GaussianBox.lift_kernel
