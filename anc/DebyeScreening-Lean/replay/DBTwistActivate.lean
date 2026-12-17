import DBTwistLocal
import DBTwistCost
import DBLawUnique

/-! Exact displacement identity in a finite continuum vessel at arbitrary
real activity. All displacement, including the active density, is on the
right hand side and only vertex coordinates are used there. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye
open Grid Twisting

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
  {V : Ω → Weight → ℂ} {Q : Square} {d z Z : ℝ} {b : Wall} {f : Test}
  {k : ℕ} {ν : Law}

theorem GaussianBox.lift_twist (hg : GaussianBox b Q d μ X)
    (hv : VertexLimit Q d μ X V) (hd : 0 < d) (hd1 : d < 1)
    (hf : tsupport f.1 ⊆ Q.inside) (s : Fin k → Bool) (w : Fin k → Weight)
    (z : ℝ) (g : Weight) :
    (∫ x, phase (RealField (f.source d) x) * Twisting.kernel z g g w s x
      ∂μ.map (rawSample X V)) =
    sourceMass d f * ∫ x, Twisting.kernel z (liftWeight f true g) (liftWeight f false g)
        (fun i => liftWeight f (s i) (w i)) s x ∂μ.map (rawSample X V) := by
  have := hg.raw_prob hv
  have he := hg.raw_exp hv hd hd1
  have h₁ := Twisting.conv z g g w s he
    ((show Continuous phase by unfold phase;fun_prop).measurable.comp
      (measurable_eval (f.source d))) (fun _ => Grid.phase_norm _)
  have h₂ := Twisting.conv z (liftWeight f true g) (liftWeight f false g)
    (fun i => liftWeight f (s i) (w i)) s he (measurable_const (a:=(1:ℂ))) (fun _ => norm_one)
  simp only [one_mul] at h₂
  refine tendsto_nhds_unique (h₁.congr' (f₂:=fun n => sourceMass d f *
    ∫ x,Twisting.approx z (liftWeight f true g) (liftWeight f false g)
       (fun i => liftWeight f (s i) (w i)) s n x ∂μ.map (rawSample X V)) ?_)
    (h₂.const_mul (sourceMass d f))
  exact Eventually.of_forall fun n =>
    (((twist_pair f z g).truncated n).mul (SourcePair.basis s w)).identity hg hv hd hd1 hf

def tiltedMark (z : ℝ) (f : Test) (s : Fin k → Bool) (w : Fin k → Weight) : Sample → ℂ :=
  Twisting.kernel z (residue f true) (residue f false) (fun i => liftWeight f (s i) (w i)) s

lemma tilt_expect (μ : Law) (P : Sample → ℝ) (F : Sample → ℂ) :
    (∫ a, F a ∂μ.tilted P) =
    (∫ a,Real.exp (P a) ∂μ)⁻¹ • ∫ a, (Real.exp (P a) : ℂ) * F a ∂μ := by
  rw [integral_tilted, ← integral_smul]
  simp_rw [div_eq_inv_mul,Complex.real_smul,Complex.ofReal_mul,mul_assoc]

theorem FiniteLaw.shift (h : FiniteLaw d z b Q ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hf : tsupport f.1 ⊆ Q.inside) (s : Fin k → Bool) (w : Fin k → Weight) :
    (∫ x, phase (RealField (f.source d) x) * vertexProd s w x ∂ν) =
      sourceMass d f * ∫ x, tiltedMark z f s w x ∂ν := by
  obtain ⟨Ω,m,μ,X,V,hg,hv,_,_,rfl⟩ := h
  erw [← tilted_map_eq μ (raw_meas hg hv) (perturbVertex_meas z Q.window),
    tilt_expect,tilt_expect,mul_smul_comm]
  congr 1
  have h₁ (a : Sample) :
      (Real.exp (perturbVertex z Q.window a) : ℂ) *
        (phase (RealField (f.source d) a) * vertexProd s w a) =
      phase (RealField (f.source d) a) * Twisting.kernel z Q.window Q.window w s a := by
    rw [Twisting.kernel,twist_eq,Complex.ofReal_exp,mul_left_comm]
  simp_rw [h₁]
  rw [hg.lift_twist hv hd hd1 hf s w z Q.window]
  apply congrArg (sourceMass d f * ·)
  apply integral_congr_ae
  filter_upwards [hg.twist_local hv hf z] with a ha
  rw [Twisting.kernel,ha,Complex.exp_add,tiltedMark,Twisting.kernel,Complex.ofReal_exp,mul_assoc]

end Debye
#print axioms Debye.FiniteLaw.shift
