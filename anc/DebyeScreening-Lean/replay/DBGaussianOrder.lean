import DBGibbsGreen
import DBActivityRisk
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Arbitrary (also singular) finite Gaussian comparisons by adding noise.
The hypotheses will be verified from the actual finite Dirichlet forms. -/
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Debye.Order
variable {ι : Type*} [Fintype ι]


abbrev CovOp (ι : Type*) [Fintype ι] := (Module.Dual ℝ (ι → ℝ)) →ₗ[ℝ] (ι → ℝ)
def Sym (A : CovOp ι) : Prop := ∀ f g : Module.Dual ℝ (ι → ℝ), f (A g) = g (A f)
def Centred (μ : Measure (ι → ℝ)) (A : CovOp ι) : Prop :=
  ∀ f : Module.Dual ℝ (ι → ℝ), (∫ x, phase (f x) ∂μ) = (Real.exp (-(f (A f))/2) : ℂ)

lemma f_basis (f : Module.Dual ℝ (ι → ℝ)) (x : ι → ℝ) :
    f x = ∑ i, (f ((Pi.basisFun ℝ ι) i)) * x i := by
  have h := congrArg f ((Pi.basisFun ℝ ι).sum_repr x)
  simpa [mul_comm] using h.symm

lemma f_source (f : Module.Dual ℝ (ι → ℝ)) :
    f = RealBox.source (fun i => f ((Pi.basisFun ℝ ι) i)) := by
  ext1 x
  rw [RealBox.source_apply, f_basis f x]

def mat (A : CovOp ι) : Matrix ι ι ℝ := Matrix.of fun i j => A (LinearMap.proj j) i

lemma matForm (A : CovOp ι) (x : ι → ℝ) :
    x ⬝ᵥ (mat A).mulVec x = RealBox.source x (A (RealBox.source x)) := by
  rw [RealBox.source_apply]
  simp [Matrix.mulVec, mat, dotProduct, RealBox.source, Finset.sum_apply, mul_comm]

lemma matPSD (A : CovOp ι) (hs : Sym A) (h : ∀ f : Module.Dual ℝ (ι → ℝ), 0 ≤ f (A f)) :
    (mat A).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact hs (LinearMap.proj j) (LinearMap.proj i)
  · intro x
    simp only [star_trivial, matForm]
    apply h

def geom [DecidableEq ι] (A : CovOp ι) : Measure (ι → ℝ) :=
  (multivariateGaussian 0 (mat A)).map WithLp.ofLp

lemma geom_prob [DecidableEq ι] (A : CovOp ι) : IsProbabilityMeasure (geom A) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

lemma geom_law [DecidableEq ι] (A : CovOp ι) (hs : Sym A) (h : ∀ f : Module.Dual ℝ (ι → ℝ), 0 ≤ f (A f)) :
    Centred (geom A) A := by
  intro f
  let w : ι → ℝ := fun i => f ((Pi.basisFun ℝ ι) i)
  have hφ (x : EuclideanSpace ℝ ι) :
      phase (f x.ofLp) = Complex.exp (↑(inner ℝ x (WithLp.toLp 2 w)) * Complex.I) := by
    simp [phase, f_basis f x.ofLp, w, PiLp.inner_apply, mul_comm]
  rw [geom, integral_map (by fun_prop) (by
    have := f.continuous_of_finiteDimensional
    unfold phase; fun_prop)]
  simp_rw [hφ]
  rw [← charFun_apply, charFun_multivariateGaussian (matPSD A hs h), matForm,
    show RealBox.source w = f from (f_source f).symm]
  simp [Complex.ofReal_exp,neg_div]

lemma cf {A : CovOp ι} {μ : Measure (ι → ℝ)} (h : Centred μ A)
    (f : StrongDual ℝ (ι → ℝ)) :
    charFunDual μ f = (Real.exp (-(f (A f.toLinearMap))/2) : ℂ) := by
  rw [charFunDual_apply]
  have he (x : ι → ℝ) : Complex.exp (↑(f x) * Complex.I) =
      phase (f.toLinearMap x) := by rw [phase,mul_comm]; rfl
  simp_rw [he]
  exact h _

lemma compare {A B : CovOp ι} {μ ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Centred μ A) (h' : Centred ν B) (hs : Sym A) (hs' : Sym B)
    (hle : ∀ f : Module.Dual ℝ (ι → ℝ), f (A f) ≤ f (B f)) :
    ∃ ξ : Measure (ι → ℝ), IsProbabilityMeasure ξ ∧
      (μ.prod ξ).map (fun p => p.1 + p.2) = ν := by
  classical
  let C := B - A
  have sc : Sym C := by
    intro f g
    simp only [C,LinearMap.sub_apply,map_sub,hs f g, hs' f g]
  have pc (f : Module.Dual ℝ (ι → ℝ)) : 0 ≤ f (C f) := by
    rw [show C = B-A from rfl,LinearMap.sub_apply,map_sub]
    exact sub_nonneg.mpr (hle _)
  have hx := geom_prob C
  refine ⟨_,hx,?_⟩
  apply Measure.ext_of_charFunDual
  rw [charFunDual_map_add_prod_eq_mul]
  funext f
  rw [Pi.mul_apply,cf h,cf h',cf (geom_law C sc pc),←Complex.ofReal_mul,←Real.exp_add]
  simp only [C, LinearMap.sub_apply,map_sub]
  congr 2
  ring

variable {κ : Type*} [Fintype κ] {J : Type*} [Fintype J]

def project (A : CovOp ι) (T : (ι → ℝ) →ₗ[ℝ] (J → ℝ)) : CovOp J :=
  T.comp (A.comp T.dualMap)

lemma project_sym {A : CovOp ι} (h : Sym A) (T : (ι → ℝ) →ₗ[ℝ] (J → ℝ)) :
    Sym (project A T) :=
  fun f g => h (f.comp T) (g.comp T)

lemma project_law {A : CovOp ι} {μ : Measure (ι → ℝ)} (h : Centred μ A)
    (T : (ι → ℝ) →ₗ[ℝ] (J → ℝ)) :
    Centred (μ.map T) (project A T) := by
  intro f
  rw [integral_map T.continuous_of_finiteDimensional.measurable.aemeasurable (by
    have := f.continuous_of_finiteDimensional
    unfold phase; fun_prop)]
  exact h (f.comp T)

def inv (B : RealBox ι) (hb : B.Grounded) : CovOp ι :=
  (LinearEquiv.ofBijective B.action (B.action_bijective hb)).symm.toLinearMap

lemma inv_eq {B : RealBox ι} (hb : B.Grounded) (l : Module.Dual ℝ (ι → ℝ)) :
    inv B hb l = B.solve l := by
  apply (B.action_bijective hb).1
  rw [B.action_solve hb]
  exact (LinearEquiv.ofBijective B.action (B.action_bijective hb)).apply_symm_apply _

lemma inv_sym {B : RealBox ι} (hb : B.Grounded) : Sym (inv B hb) := by
  intro f g
  rw [inv_eq,inv_eq, ← B.polar_solve hb f, B.polar_symm, B.polar_solve hb g]

lemma inv_law {B : RealBox ι} (hb : B.Grounded) : Centred B.bare.law (inv B hb) := by
  intro f
  rw [inv_eq]
  exact B.bare.gaussian_characteristic hb (fun _ => rfl) f

/-- Domination from a right energy lift; no assumptions on full rank of any
of the output maps, nor linearity or measurability of the lift witness. -/
theorem compare_lift {B : RealBox ι} {D : RealBox κ} (hb : B.Grounded) (hd : D.Grounded)
    (T : (ι → ℝ) →ₗ[ℝ] (J → ℝ)) (U : (κ → ℝ) →ₗ[ℝ] (J → ℝ))
    (lift : ∀ x, ∃ y, U y = T x ∧ D.q y ≤ B.q x) :
    ∃ ξ : Measure (J → ℝ), IsProbabilityMeasure ξ ∧
      ((B.bare.law.map T).prod ξ).map (fun p => p.1 + p.2) = D.bare.law.map U := by
  have ib := B.bare.prob hb
  have id' := D.bare.prob hd
  have := (Measure.isProbabilityMeasure_map_iff
    T.continuous_of_finiteDimensional.measurable.aemeasurable (μ:=B.bare.law)).2 ib
  have := (Measure.isProbabilityMeasure_map_iff
    U.continuous_of_finiteDimensional.measurable.aemeasurable (μ:=D.bare.law)).2 id'
  apply compare (project_law (inv_law hb) T) (project_law (inv_law hd) U)
    (project_sym (inv_sym hb) T) (project_sym (inv_sym hd) U)
  intro f
  change (f.comp T) (inv B hb (f.comp T)) ≤ (f.comp U) (inv D hd (f.comp U))
  rw [inv_eq,inv_eq]
  apply (B.dualVar_isLUB hb (f.comp T)).2
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,he,hq⟩ := lift x
  apply le_trans _ ((D.dualVar_isLUB hd (f.comp U)).1 ⟨y,rfl⟩)
  simpa only [LinearMap.comp_apply,he] using sub_le_sub_left hq (2 * f (T x))

end Debye.Order

