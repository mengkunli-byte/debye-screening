import DBAnglePair

/-! Order for finite products of paired characters from their actual Gaussian
characteristic functions. Both laws may contain an independent Haar constant. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Angular
open Grid
variable {ι Ω Ψ E F : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ψ]
  {μ : Measure Ω} {ν : Measure Ψ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {v : ι → E} {w : ι → F} {q p : ι → ℤ}
  {f : Ω → ι → ℝ} {g : Ψ → ι → ℝ}

structure FourierLaw (μ : Measure Ω) (f : Ω → ι → ℝ) (v : ι → E) (q : ι → ℤ) : Prop where
  meas : ∀ i, Measurable (fun x => f x i)
  integ : ∀ a : ι → ℤ, (∫ x, wave (f x) a ∂μ) = (fourier v q a : ℂ)

lemma FourierLaw.int (h : FourierLaw μ f v q) (a : ι → ℤ) :
    Integrable (fun x => wave (f x) a) μ := by
  have hφ : Continuous phase := by unfold phase; fun_prop
  have hh : Measurable (fun x => wave (f x) a) := hφ.measurable.comp
    (Finset.measurable_sum _ fun i _ => measurable_const.mul (h.meas i))
  exact (integrable_const (1:ℝ)).mono' hh.aestronglyMeasurable
    (ae_of_all _ fun x => (Grid.phase_norm _).le)

def func (a b : ι → ℝ) (f : Ω → ι → ℝ) (g : Ψ → ι → ℝ) (z : Ω × Ψ) :=
  ∏ i, (a i*Real.cos (f z.1 i) + b i*Real.cos (g z.2 i))

lemma cosine_order (hf : FourierLaw μ f v q) (hg : FourierLaw ν g w p)
    (h : Majorizes v w q) (hp : p = q ∨ p = 0) (a b : ι → ℝ) (hab : ∀ i, |a i| ≤ b i) :
    0 ≤ ∫ z,func a b f g z ∂(μ.prod ν) := by
  let term := fun x y : Sign ι => fun z : Ω × Ψ =>
    (multiplier a b x y:ℂ) * wave (f z.1) (diff x y) * wave (g z.2) (together x y)
  have hi (x y : Sign ι) : Integrable (term x y) (μ.prod ν) :=
    ((hf.int (diff x y)).const_mul _).mul_prod (hg.int (together x y))
  have ha (x y : Sign ι) : (∫ z,term x y z ∂(μ.prod ν)) =
      (multiplier a b x y : ℂ) * (fourier v q (diff x y) * (fourier w p (together x y):ℂ)) := by
    rw [show term x y = (fun z : Ω × Ψ => (multiplier a b x y : ℂ) *
      wave (f z.1) (diff x y) * wave (g z.2) (together x y)) from rfl,
      integral_prod_mul (fun z => (multiplier a b x y:ℂ) * wave (f z) (diff x y))
        (fun z => wave (g z) (together x y)),
      integral_const_mul,hf.integ,hg.integ,mul_assoc]
  have he (z : Ω × Ψ) : (func a b f g z : ℂ) = ∑ x : Sign ι,∑ y : Sign ι,term x y z :=
    pair_product a b (f z.1) (g z.2)
  convert pair_positive h hp a b hab using 1
  apply Complex.ofReal_injective
  refine (integral_ofReal (𝕜:=ℂ) (f:=func a b f g) (μ:=μ.prod ν)).symm.trans ?_
  change (∫ z,(func a b f g z:ℂ) ∂μ.prod ν) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  simp_rw [integral_finsetSum _ (fun y _ => hi _ y),ha]
  simp
end Debye.Angular
