import DBCloudCov
open Finset MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory ENNReal
noncomputable section
namespace Debye.Grid
open Recovery (atPhase)
variable {n m k J : ℕ} {d σ e ε:ℝ}

def phaseCorner {m:ℕ} (hm:0<m) : Site (4*m) :=
   (⟨0,by omega⟩,⟨0,by omega⟩)

def tile (m:ℕ) (a b:Bool) : Site m ↪ Site (4*m) where
  toFun i := (⟨i.1.val + (if a then m else 0),by split <;> omega⟩,
              ⟨i.2.val + (if b then m else 0),by split <;> omega⟩)
  inj' := by
    intro i j h
    simpa [Prod.ext_iff, Fin.ext_iff] using h

@[simp] lemma tile_x (a b:Bool) (i:Site m) :
    (tile m a b i).1.val = i.1.val + (if a then m else 0) := rfl
@[simp] lemma tile_y (a b:Bool) (i:Site m) :
    (tile m a b i).2.val = i.2.val + (if b then m else 0) := rfl

def block (m:ℕ) (a b:Bool) (x:Heights (4*m)) :=
  fullMean (x ∘ tile m a b)

def coarseInc (m:ℕ) (a:Bool) (x:Heights (4*m)) :=
   block m a (!a) x - block m false false x

def coarseArg (hm:0<m) (x:Heights (4*m)) :=
   block m false false x - x (phaseCorner hm)

def readout {m:ℕ} (hm:0<m) (x:Heights (4*m)) (i:Site (4*m)) :=
   atPhase (x i-x (phaseCorner hm))

lemma readout_cont (hm:0<m) : Continuous (readout hm) := by
  unfold readout atPhase
  fun_prop

lemma block_add (a b:Bool) (x y:Heights (4*m)) :
    block m a b (x+y) = block m a b x + block m a b y := by
  simp [block,fullMean,sum_add_distrib,add_div]
lemma block_gauge (hm:0<m) (a b:Bool) (o:Site (4*m)) (x:Heights (4*m)) :
    block m a b (gauge o x) = block m a b x - x o := by
  simp only [block,fullMean,Function.comp_apply,gauge, LinearMap.pi_apply,
    LinearMap.sub_apply,LinearMap.proj_apply,sum_sub_distrib,sum_const,card_univ,
    site_card,nsmul_eq_mul,Nat.cast_pow]
  field_simp

lemma block_cont (m:ℕ) (a b:Bool) : Continuous (block m a b) := by
  unfold block fullMean; simp only [Function.comp_apply]; fun_prop

lemma cloud_obs (hm:0<m) (x:Heights (4*m)) :
    Recovery.obs (cloudField m) m x = readout hm x := by
  have ho : Recovery.grid 1 (4*m) (phaseCorner hm)=0 := by
    ext i; fin_cases i <;> simp [Recovery.grid,phaseCorner]
  have hz := cloudField_grid (phaseCorner hm)
  rw [ho] at hz
  ext1 i
  rw [Recovery.obs,cloudField_grid,hz]
  rfl

def offset (m:ℕ) (a b:Bool) : Recovery.Plane :=
   EuclideanSpace.single 0 (if a then (m:ℝ) else 0) +
    EuclideanSpace.single 1 (if b then (m:ℝ) else 0)

lemma cloud_shift_mean (a b:Bool) (x:Heights (4*m)) :
    Recovery.shiftedMean (cloudField m) m
      (offset m a b) x =
        block m a b x := by
  have hh (i:Site m) : Recovery.grid 1 m i + offset m a b =
      Recovery.grid 1 (4*m) (tile m a b i) := by
    ext j
    fin_cases j <;> simp [Recovery.grid,offset,apply_ite Nat.cast]
  unfold Recovery.shiftedMean block fullMean
  simp only [hh,cloudField_grid, Function.comp_apply,ContinuousLinearMap.proj_apply]

lemma offset_aligned (hJ:2^J∣m) (a b:Bool) : Recovery.Aligned m J (offset m a b) := by
  have hu (c:Bool) : ∃y:ℕ, (if c then (m:ℝ) else 0) = (2:ℝ)^J*y ∧
        (if c then (m:ℝ) else 0) ≤ m := by
    obtain ⟨k,rfl⟩ := hJ
    cases c
    · exact ⟨0,by simp⟩
    · exact ⟨k,by simp⟩
  intro i
  fin_cases i
  · simpa [offset] using hu a
  · simpa [offset] using hu b

def Chart (hm:0<m) (ε:ℝ) (μ:Measure (Heights (4*m))) :=
   (∃ P:(Site (4*m)→ℂ) → ℂ, Measurable P ∧
     (∫⁻x, ENNReal.ofReal ‖P (readout hm x)-atPhase (coarseArg hm x)‖ ∂μ) ≤
          ENNReal.ofReal ε) ∧
   ∀a:Bool, ∃ P:(Site (4*m)→ℂ) → ℝ, Measurable P ∧
     (∫⁻x, ENNReal.ofReal ((P (readout hm x)-coarseInc m a x)^2) ∂μ) ≤
          ENNReal.ofReal ε

theorem forecast_chart (ha:0≤d) (ht:d<2)
    (h:Recovery.AngleForecast d e) (hε:0<ε) :
   ∃ m:ℕ, ∃hm:0<m, ∀ {μ:Measure (Heights (4*m))}, IsGaussian μ →
     Recovery.LogCloud μ (cloudField m) m d e → Chart hm ε μ := by
  obtain ⟨J,hk⟩ := exists_nat_gt (Recovery.travelConstant d e/ε)
  have hj : 0<J :=
    Nat.cast_pos (α:=ℝ) |>.mp <| lt_of_le_of_lt
      (div_nonneg (Recovery.travel_nonneg ha ht) hε.le) hk
  obtain ⟨m,hm,hj',hp⟩ := h ε hε J
  refine ⟨m,hm,?_⟩
  intro μ hμ hg
  constructor
  · obtain ⟨P,hP,hr⟩ := hp hg
    refine ⟨P,hP,?_⟩
    have ho : Recovery.grid 1 (4*m) (phaseCorner hm)=0 := by
      ext i; fin_cases i <;> simp [Recovery.grid,phaseCorner]
    have hz := cloudField_grid (phaseCorner hm)
    rw [ho] at hz
    have h0 (x:Heights (4*m)) : Recovery.cloudMean (cloudField m) m x =
        block m false false x := by
      have he := cloud_shift_mean false false x
      have hu : offset m false false = 0 := by ext i; fin_cases i <;> simp [offset]
      simp only [Recovery.shiftedMean,hu,add_zero] at he
      exact he
    change (∫⁻x, ENNReal.ofReal ‖P (Recovery.obs (cloudField m) m x) -
         atPhase (Recovery.cloudMean (cloudField m) m x - cloudField m 0 x)‖ ∂μ) ≤ _ at hr
    simp only [cloud_obs hm,h0,hz] at hr
    exact hr
  · intro a
    obtain ⟨P,hP,hr⟩ := hg.shift ha ht hj hm le_rfl
      (offset_aligned hj' false false) (offset_aligned hj' a (!a))
    refine ⟨P,hP.measurable,?_⟩
    have h1 := Recovery.obs_mem (μ:=μ) (F:=cloudField m) P hP
    have h2 := h1.sub ((Recovery.shifted_mem (F:=cloudField m) (k:=m) (U:=offset m a (!a))).sub
      (Recovery.shifted_mem (F:=cloudField m) (k:=m) (U:=offset m false false)))
    have h3 := ofReal_integral_eq_lintegral_ofReal h2.integrable_sq
      (Filter.Eventually.of_forall fun _=>sq_nonneg _)
    simp only [Pi.sub_apply,cloud_obs hm,cloud_shift_mean] at h3 hr
    rw [show ((m:ℝ)/m)=1 from div_self (by positivity),one_pow,mul_one] at hr
    refine le_trans (le_of_eq h3.symm) (ENNReal.ofReal_le_ofReal (hr.trans ?_))
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hk
    linarith

end Debye.Grid

