import DBCloudChart
open Finset MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory ENNReal
noncomputable section
namespace Debye.Grid
open Recovery (atPhase)
variable {n m : ℕ} {d σ e ε:ℝ}

lemma freeze_noise {Ω:Type} [MeasurableSpace Ω]
    (μ:Measure Ω) [SFinite μ] (ξ:Measure (Heights m)) [IsProbabilityMeasure ξ]
    (hε:0<ε) (T:Ω→Heights m) (ht:Measurable T)
    (o:Site m) (L:Heights m→ℝ≥0∞) (hL:Measurable L)
    (h:(∫⁻x,L x ∂((μ.prod ξ).map fun p => gauge o (T p.1)+p.2)) ≤ ENNReal.ofReal ε) :
    ∃y, (∫⁻x,L (gauge o x + y) ∂μ.map T) ≤ ENNReal.ofReal (2*ε) := by
  have hu := (gauge o).continuous_of_finiteDimensional.measurable
  have hv : Measurable (fun p:Ω×Heights m => gauge o (T p.1)+p.2) := (hu.comp (ht.comp (measurable_fst (β:=Heights m)))).add measurable_snd
  rw [lintegral_map hL hv,lintegral_prod_symm _ (show Measurable (fun p:Ω×Heights m => L (gauge o (T p.1)+p.2)) from hL.comp hv).aemeasurable] at h
  by_contra! hn
  have hj : ENNReal.ofReal (2*ε) ≤ ENNReal.ofReal ε := by
    refine le_trans ?_ h
    rw [←show (∫⁻_:Heights m,ENNReal.ofReal (2*ε) ∂ξ)=ENNReal.ofReal (2*ε) by simp]
    refine lintegral_mono fun y => ?_
    have hy := hn y
    rw [lintegral_map (show Measurable (fun x=>L (gauge o x+y)) from hL.comp (hu.add measurable_const)) ht] at hy
    exact hy.le
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (show ε<2*ε by linarith) |>.not_ge <| hj

lemma atPhase_add (s t:ℝ) : atPhase (s+t)=atPhase s*atPhase t := by
  simp [Recovery.atPhase,add_mul, Complex.exp_add]

lemma atPhase_norm (s:ℝ) : ‖atPhase s‖=1 := Complex.norm_exp_ofReal_mul_I _

lemma read_sum (hm:0<m) (x y:Heights (4*m)) :
    readout hm (gauge (phaseCorner hm) x+y) = readout hm x * readout hm y := by
  ext1 i
  simp only [readout,gauge,LinearMap.pi_apply,Pi.add_apply, LinearMap.sub_apply,
    LinearMap.proj_apply,Pi.mul_apply,←atPhase_add]
  congr 1; ring

lemma coarseArg_sum (hm:0<m) (x y:Heights (4*m)) :
    coarseArg hm (gauge (phaseCorner hm) x + y)=coarseArg hm x+coarseArg hm y := by
  rw [coarseArg,block_add,block_gauge hm]
  simp only [coarseArg,Pi.add_apply,gauge,LinearMap.pi_apply,LinearMap.sub_apply,
    LinearMap.proj_apply]
  ring

lemma coarseInc_sum (hm:0<m) (x y:Heights (4*m)) (a:Bool) :
    coarseInc m a (gauge (phaseCorner hm) x + y) = coarseInc m a x + coarseInc m a y := by
  simp only [coarseInc,block_add,block_gauge hm]
  ring

lemma coarseArg_cont (hm:0<m) : Continuous (coarseArg hm) :=
  (block_cont _ _ _).sub (continuous_apply _)

lemma coarseInc_cont (m:ℕ) (a:Bool) : Continuous (coarseInc m a) :=
  (block_cont _ _ _).sub (block_cont _ _ _)

lemma phase_restore (z:ℂ) (s t:ℝ) :
   ‖z * atPhase (-t) - atPhase s‖=‖z - atPhase (s+t)‖ := by
  rw [←show 1*‖z - atPhase (s+t)‖ = ‖z - atPhase (s+t)‖ from one_mul _,
    ←atPhase_norm (-t),←norm_mul,mul_sub,←atPhase_add,show -t+(s+t)=s by ring,mul_comm z]

lemma Chart.freeze {Ω:Type} [MeasurableSpace Ω]
    (μ:Measure Ω) [SFinite μ] (ξ:Measure (Heights (4*m))) [IsProbabilityMeasure ξ]
    (hε:0<ε) (T:Ω→Heights (4*m)) (ht:Measurable T)
    (hm:0<m)
    (h:Chart hm ε ((μ.prod ξ).map fun p => gauge (phaseCorner hm) (T p.1)+p.2)) :
    Chart hm (2*ε) (μ.map T) := by
  constructor
  · obtain ⟨P,hP,h⟩ := h.1
    have h1 := readout_cont hm
    have h2 := coarseArg_cont hm
    obtain ⟨y,hy⟩ := freeze_noise μ ξ hε T ht (phaseCorner hm)
      (fun x=>ENNReal.ofReal ‖P (readout hm x)-atPhase (coarseArg hm x)‖)
      (by unfold atPhase; fun_prop) h
    refine ⟨fun z => P (z * readout hm y) * atPhase (-coarseArg hm y),by fun_prop,?_⟩
    simp only [read_sum,coarseArg_sum] at hy
    simp_rw [phase_restore]
    exact hy
  · intro a
    obtain ⟨P,hP,h⟩ := h.2 a
    have h1 := readout_cont hm
    have h2 := coarseInc_cont m a
    obtain ⟨y,hy⟩ := freeze_noise μ ξ hε T ht (phaseCorner hm)
      (fun x=>ENNReal.ofReal ((P (readout hm x)-coarseInc m a x)^2)) (by fun_prop) h
    refine ⟨fun z => P (z * readout hm y) - coarseInc m a y,by fun_prop,?_⟩
    simp only [read_sum,coarseInc_sum] at hy
    simp_rw [sub_sub,add_comm (coarseInc m a y)]
    exact hy

def LocalForecast (hd:0<d) (σ:ℝ) :=
  ∀ ε:ℝ, 0<ε → ∃ m:ℕ, ∃ hm:0<m, ∃ L:ℕ, 4*m≤L ∧
    ∀ {n:ℕ} (b p:Site n), Buffer p L → ∀T:Site (4*m) ↪ Site n, Translated T p →
      Chart hm ε ((waveGaussian b hd σ).map (patchMap T))

theorem local_forecast (hd:0<d) (ht:d<1) (hσ:0≤σ)
    (hA:∀ e:ℝ,Recovery.AngleForecast (2*((d+1)/2)) e) :
    LocalForecast hd σ := by
  let d' := (d+1)/2
  have hd' : d<d' := by unfold d'; linarith
  obtain ⟨e,he⟩ := log_ready hd hd' σ
  intro ε hε
  have hh := forecast_chart (show 0≤2*d' by unfold d'; positivity)
      (by unfold d'; linarith) (hA e) (show 0<ε/2 by positivity)
  obtain ⟨m,hm,h⟩ := hh
  obtain ⟨L,hL,hg⟩ := he (4*m) (by omega)
  refine ⟨m,hm,L,hL,?_⟩
  intro n b p hp T hT
  have hu : CloudBound d' e T (waveCov b hd σ) := hg b p hp T hT
  obtain ⟨ξ,hξ,hν⟩ := hu.enlarge (phaseCorner hm) hσ
  have := wave_gaussian b hd hσ
  have hs := Chart.freeze (waveGaussian b hd σ) ξ (show 0<ε/2 by positivity)
     (patchMap T) (patchMap T).continuous_of_finiteDimensional.measurable hm
     (h hν.1 hν.2)
  rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at hs

end Debye.Grid

