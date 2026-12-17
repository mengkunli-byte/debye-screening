import DBWaveAngles
open Finset MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory ENNReal
noncomputable section
namespace Debye.Grid
open Recovery (atPhase)
variable {n m k L : ℕ} {d σ ε A:ℝ}

structure Compass (m k:ℕ) where
  P : Site k → (Site (4*m)→ℂ) → ℂ
  G : Site k × Site k → (Site (4*m)→ℂ) → ℝ
  measP : ∀i,Measurable (P i)
  measG : ∀e,Measurable (G e)

namespace Pavement
variable (W:Pavement m L n k) (hm:0<m) (C:Compass m k) (A:ℝ)
def alpha (i:Site k) (θ:Site n → ℂ) :=
  (θ (W.T i (phaseCorner hm))).arg + (C.P i (W.localObs hm i θ)).arg

def heading (i:Site k) (x:Heights n) : ℝ :=
  lag (C.P i (readout hm (patchMap (W.T i) x))) (coarseArg hm (patchMap (W.T i) x))

def delta (e:Site k×Site k) (x:Heights n) : ℝ :=
  C.G e (readout hm (patchMap (W.T e.1) x))

def slips (x:Heights n) : Lift.Data k := fun e =>
  round ((Lift.clip A (W.delta hm C e x) - (W.centre e.2 x - W.centre e.1 x)
           - W.heading hm C e.2 x + W.heading hm C e.1 x)/(2*Real.pi))

def observed (θ:Site n→ℂ) : Lift.Data k := fun e =>
  round ((Lift.clip A (C.G e (W.localObs hm e.1 θ)) - W.alpha hm C e.2 θ +
            W.alpha hm C e.1 θ)/(2*Real.pi))

def stitched (i:Site k) (θ:Site n→ℂ) :=
   W.alpha hm C i θ + 2*Real.pi*(Lift.R (W.observed hm C A θ) i : ℝ)

lemma alpha_eq (i:Site k) (x:Heights n) (t:ℝ) :
    ∃p:ℤ,W.alpha hm C i (Sensor.wrap (fun j=>x j+t))=
      W.centre i x+t+W.heading hm C i x+2*Real.pi*p := by
  apply atPhase_eq
  rw [alpha,obs_wrap]
  simp only [Sensor.wrap,phase_at]
  rw [atPhase_add,atPhase_arg, ← lag_arg _ (coarseArg hm (patchMap (W.T i) x)),
    ←atPhase_add]
  congr 1
  change x _+t+(W.centre i x-x _+W.heading hm C i x)=_
  ring

theorem stitched_eq (x:Heights n) (t:ℝ) :
    ∃u:ℤ,∀i,W.stitched hm C A i (Sensor.wrap (fun j=>x j+t)) =
      W.centre i x+t + W.heading hm C i x + 2*Real.pi*(Lift.R (W.slips hm C A x) i : ℝ)
          + 2*Real.pi*u := by
  choose p hp using fun i => W.alpha_eq hm C i x t
  have hu : W.observed hm C A (Sensor.wrap (fun j=>x j+t)) =
      W.slips hm C A x - Lift.grad p := by
    ext e
    simp only [Pi.sub_apply,observed,hp,obs_wrap,slips,Lift.grad,delta]
    rw [←round_sub_intCast]
    congr 1
    push_cast;field_simp;ring
  obtain ⟨u,hu'⟩ := Lift.R_shift (W.slips hm C A x) p
  refine ⟨u,fun i => ?_⟩
  rw [stitched,hp,hu,hu']
  push_cast;ring

lemma centre_meas (i:Site k) : Measurable (W.centre i) :=
  (block_cont m false false).measurable.comp (patchMap (W.T i)).continuous_of_finiteDimensional.measurable

lemma heading_meas (i:Site k) : Measurable (W.heading hm C i) := by
  have hy : Continuous (coarseArg hm) := (block_cont _ _ _).sub (continuous_apply _)
  have hp := C.measP i
  have hr := readout_cont hm
  have ht := (patchMap (W.T i)).continuous_of_finiteDimensional
  unfold heading lag atPhase;fun_prop

lemma heading_local (i:Site k) : InPatch (W.p i) (3*m) (W.heading hm C i) := by
  intro x y z h
  rw [heading,heading,W.obs_near hm i x y z h]
  congr 1
  change W.centre i x-x _ = W.centre i y-y _
  linarith [W.centre_diff i x y z h hm, h _ (W.near i (phaseCorner hm))]

lemma delta_meas (e:Site k×Site k) : Measurable (W.delta hm C e) :=
  (C.measG e).comp ((readout_cont hm).measurable.comp
    (patchMap (W.T e.1)).continuous_of_finiteDimensional.measurable)

lemma slips_meas : Measurable (W.slips hm C A) := by
  refine Measurable.of_eval fun e => ?_
  unfold slips
  apply Lift.int_round_meas.comp
  exact (((((Lift.clip_meas A).comp (W.delta_meas hm C e)).sub
    ((W.centre_meas e.2).sub (W.centre_meas e.1))).sub
    (W.heading_meas hm C e.2)).add (W.heading_meas hm C e.1)).div_const _

lemma slips_local (e:Site k×Site k) (he:e∈bonds k) :
   InPatch (W.p e.1) (4*m) (fun x => (W.slips hm C A x e:ℝ)) := by
  intro x y z h
  have h₁ (j) (hj:shellIdx (W.p e.1) j ≤ 3*m) := h j (by omega)
  have h₂ (j) (hj:shellIdx (W.p e.2) j ≤ 3*m) := h j
    ((shell_tri _ (W.p e.2) _).trans (by have := W.smooth e he; omega))
  have hc : W.centre e.2 x-W.centre e.1 x=W.centre e.2 y-W.centre e.1 y := by
    linarith [W.centre_diff _ _ _ _ h₁ hm,W.centre_diff _ _ _ _ h₂ hm]
  simp only [slips,delta,hc,W.heading_local hm C _ _ _ _ h₁,W.heading_local hm C _ _ _ _ h₂,
    W.obs_near hm _ _ _ _ h₁]

lemma obs_meas (i:Site k) : Measurable (W.localObs hm i) :=
  Measurable.of_eval fun j => (measurable_pi_apply (W.T i j)).div (measurable_pi_apply (W.T i (phaseCorner hm)))

lemma alpha_meas (i:Site k) : Measurable (W.alpha hm C i) := by
  have h := (C.measP i).comp (W.obs_meas hm i)
  unfold alpha;fun_prop

lemma observed_meas : Measurable (W.observed hm C A) := by
  refine Measurable.of_eval fun e => ?_
  unfold observed
  apply Lift.int_round_meas.comp
  exact ((((Lift.clip_meas A).comp ((C.measG e).comp (W.obs_meas hm _))).sub
    (W.alpha_meas hm C _)).add (W.alpha_meas hm C _)).div_const _

lemma stitched_meas (i:Site k) : Measurable (W.stitched hm C A i) :=
  (W.alpha_meas hm C i).add
    ((measurable_of_countable (fun w:Lift.Data k=>2*Real.pi*(Lift.R w i:ℝ))).comp
      (W.observed_meas hm C A))

theorem compass_of_chart (μ:Measure (Heights n))
    (hc:∀i, Chart hm ε (μ.map (patchMap (W.T i)))) :
    ∃C:Compass m k,
      (∀ i,(∫⁻x, ENNReal.ofReal |W.heading hm C i x| ∂μ) ≤ ENNReal.ofReal (Real.pi*ε)) ∧
      (∀ e,(∫⁻x, ENNReal.ofReal ((W.delta hm C e x-incL (W.T e.1) (W.a e) x)^2) ∂μ)
                 ≤ ENNReal.ofReal ε) := by
  choose P hp h₁ using fun i => (hc i).1
  choose G hg h₂ using fun e:Site k×Site k => (hc e.1).2 (W.a e)
  refine ⟨⟨P,G,hp,hg⟩,fun i => ?_,fun e => ?_⟩
  · have hh := h₁ i
    have hy : Continuous (coarseArg hm) := (block_cont _ _ _).sub (continuous_apply _)
    rw [lintegral_map _ (patchMap (W.T i)).continuous_of_finiteDimensional.measurable] at hh
    · rw [ENNReal.ofReal_mul Real.pi_pos.le]
      refine le_trans ?_ (mul_le_mul_right hh _)
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      rw [← ENNReal.ofReal_mul Real.pi_pos.le]
      exact ENNReal.ofReal_le_ofReal (lag_price _ _)
    · have hu := hp i
      have hv := readout_cont hm
      unfold atPhase; fun_prop
  · have hh := h₂ e
    have hy : Continuous (coarseInc m (W.a e)) :=
      (block_cont _ _ _).sub (block_cont _ _ _)
    rw [lintegral_map _ (patchMap (W.T e.1)).continuous_of_finiteDimensional.measurable] at hh
    · simp only [incL_apply]
      exact hh
    · have := hg e
      have := readout_cont hm
      fun_prop

end Pavement

end Debye.Grid

