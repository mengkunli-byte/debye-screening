import DBBLVariance
import DBOracle
import DBLocalize
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace Debye.Order
variable {ι : Type} [Fintype ι] {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    {C : CovOp ι}

lemma Centred.image (h:Centred μ C) (hc:∀ f : Sensor.Observable ι,0 ≤ f (C f))
    (u: StrongDual ℝ (ι → ℝ)) : μ.map u = gaussianReal 0
      ⟨u (C u.toLinearMap), hc u.toLinearMap⟩ := by
  let v : NNReal := ⟨u (C u.toLinearMap), hc u.toLinearMap⟩
  have hp : IsProbabilityMeasure (gaussianReal 0 v) := inferInstance
  change μ.map u = gaussianReal 0 v
  apply Measure.ext_of_charFun
  ext1 t
  have hh (x:ι → ℝ) : Complex.exp (↑(inner ℝ (u x) t) * Complex.I) =
      phase ((t • u.toLinearMap) x) := by
    simp [phase,mul_comm]
  rw [charFun_apply, integral_map u.continuous.aemeasurable (by fun_prop)]
  simp_rw [hh]
  rw [h _,charFun_gaussianReal]
  simp only [Complex.ofReal_exp,map_smul,LinearMap.smul_apply,smul_eq_mul,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_mul,
    Complex.ofReal_zero,mul_zero,zero_mul,zero_sub]
  congr 1
  change -(↑t*(↑t*↑(u (C u.toLinearMap)))) / (2:ℂ) = _
  rw [show (v:ℝ) = u (C u.toLinearMap) from rfl]
  ring

lemma Centred.mean (h:Centred μ C) (hc:∀ f : Sensor.Observable ι,0 ≤ f (C f))
    (u:StrongDual ℝ (ι → ℝ)) : (∫ x,u x ∂μ)=0 := by
  have he := h.image hc u
  have hi := integral_id_gaussianReal (μ:=0) (v:=⟨u (C u.toLinearMap),hc _⟩)
  rw [←he,integral_map u.continuous.aemeasurable (by fun_prop)] at hi
  exact hi

lemma Centred.var (h:Centred μ C) (hc:∀ f : Sensor.Observable ι,0 ≤ f (C f))
    (u:StrongDual ℝ (ι → ℝ)) : Var[⇑u;μ] = u (C u.toLinearMap) := by
  have he := h.image hc u
  have hi := variance_id_gaussianReal (μ:=0) (v:=⟨u (C u.toLinearMap),hc _⟩)
  rw [←he,variance_map aemeasurable_id u.continuous.aemeasurable] at hi
  exact hi

lemma Centred.gauss (h:Centred μ C) (hc:∀ f : Sensor.Observable ι,0 ≤ f (C f)) : IsGaussian μ := by
  constructor
  intro u
  rw [h.mean hc u,h.var hc u,h.image hc u]
  congr 1
  ext
  exact (Real.coe_toNNReal _ (hc u.toLinearMap)).symm

lemma Centred.Q (h:Centred μ C) (hc:∀ f : Sensor.Observable ι,0 ≤ f (C f))
    (u:StrongDual ℝ (ι → ℝ)) : covarianceBilinDual μ u u = u (C u.toLinearMap) := by
  have := h.gauss hc
  rw [← h.var hc u,variance_eq_integral u.continuous.aemeasurable,
    covarianceBilinDual_apply IsGaussian.memLp_two_id]
  simp only [pow_two]
end Debye.Order

namespace Debye.Grid
open Shell
variable {n r : ℕ} {d σ : ℝ} {b: Site n}
def waveCov (b:Site n) (hd:0<d) (σ : ℝ) :=
  Order.inv _ (anchored b d hd) + isotropic σ
def waveGaussian (b:Site n) (hd:0<d) (σ:ℝ) := Order.geom (waveCov b hd σ)

lemma wave_value (b:Site n) (hd:0<d) (σ:ℝ) (f:Sensor.Observable (Site n)) :
    f (waveCov b hd σ f) = (anchor b d).dualVar f +
       σ * ∑ i, f ((Pi.basisFun ℝ (Site n)) i)^2 := by
  unfold waveCov
  rw [LinearMap.add_apply, map_add, Order.inv_eq,iso_pair]
  simp only [pow_two]
  rfl

lemma wave_pos (b:Site n) (hd:0<d) (hσ:0≤σ) (f:Sensor.Observable (Site n)) :
    0 ≤ f (waveCov b hd σ f) := by
  rw [wave_value]
  exact add_nonneg (RealBox.dualVar_nonneg _ (anchored _ _ hd) _)
    (mul_nonneg hσ (sum_nonneg fun _ _ => sq_nonneg _))

lemma wave_signal (b:Site n) (hd:0<d) (hσ:0≤σ) :
    Order.Centred (waveGaussian b hd σ) (waveCov b hd σ) := by
  refine Order.geom_law _ ?_ (wave_pos b hd hσ)
  intro f g
  simp only [waveCov,LinearMap.add_apply,map_add,
    Order.inv_sym (anchored b d hd) f g, iso_pair, mul_comm (g _) (f _)]

lemma wave_gaussian (b:Site n) (hd:0<d) (hσ:0≤σ) :
    IsGaussian (waveGaussian b hd σ) := by
  have : IsProbabilityMeasure (waveGaussian b hd σ) := Order.geom_prob _
  exact (wave_signal b hd hσ).gauss (wave_pos _ _ hσ)

lemma wave_zero (b:Site n) (hd:0<d) (hσ:0≤σ) :
    letI := wave_gaussian b hd hσ
    GBL.ZeroMean (waveGaussian b hd σ) := by
  have := wave_gaussian b hd hσ
  exact (wave_signal b hd hσ).mean (wave_pos _ _ hσ)

lemma wave_Q (b:Site n) (hd:0<d) (hσ:0≤σ)
    (u:StrongDual ℝ (Heights n)) :
    covarianceBilinDual (waveGaussian b hd σ) u u =
      (anchor b d).dualVar u.toLinearMap +
       σ * ∑ i, u ((Pi.basisFun ℝ (Site n)) i)^2 := by
  have : IsProbabilityMeasure (waveGaussian b hd σ) := Order.geom_prob _
  rw [(wave_signal b hd hσ).Q (wave_pos _ _ hσ) u]
  exact wave_value b hd σ u.toLinearMap

end Debye.Grid

