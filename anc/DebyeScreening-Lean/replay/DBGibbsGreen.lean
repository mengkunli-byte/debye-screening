import DBGridMarks
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The finite Green form comes from the actual grounded energy, not from
a postulated Gaussian characteristic function or a quadrature approximation. -/
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section

namespace Debye.RealBox
variable {ι : Type*} [Fintype ι] (B : RealBox ι)

def polar (x y : ι → ℝ) : ℝ :=
  (∑ i, B.mass i * x i * y i) +
    ∑ e ∈ B.bonds, B.K * (x e.1 - x e.2) * (y e.1 - y e.2)

lemma polar_diag (x : ι → ℝ) : B.polar x x = B.q x := by
  simp only [polar, q, sq, mul_assoc]

lemma polar_symm (x y : ι → ℝ) : B.polar x y = B.polar y x := by
  unfold polar
  exact congrArg₂ _ (sum_congr rfl fun _ _ => by ring)
    (sum_congr rfl fun _ _ => by ring)

lemma polar_add (x y z : ι → ℝ) : B.polar x (y+z) = B.polar x y + B.polar x z := by
  simp only [polar, Pi.add_apply, add_sub_add_comm, mul_add, sum_add_distrib]
  ring

lemma polar_scale (a : ℝ) (x y : ι → ℝ) : B.polar x (a • y) = a • B.polar x y := by
  simp only [polar, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_add, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => by ring)
    (sum_congr rfl fun _ _ => by ring)

def action : (ι → ℝ) →ₗ[ℝ] Module.Dual ℝ (ι → ℝ) :=
  LinearMap.mk₂ ℝ B.polar
    (fun x y z => by rw [B.polar_symm, B.polar_add, B.polar_symm x, B.polar_symm y])
    (fun a x z => by rw [B.polar_symm, B.polar_scale, B.polar_symm x])
    B.polar_add B.polar_scale

lemma action_apply (x y : ι → ℝ) : B.action x y = B.polar x y := rfl

theorem action_bijective (h : B.Grounded) : Function.Bijective B.action := by
  have hi : Function.Injective B.action := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have he : B.q x = 0 := by
      rw [← B.polar_diag, ← B.action_apply, hx]
      rfl
    exact (B.q_pos h hne).ne' he
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi⟩

def solve (l : Module.Dual ℝ (ι → ℝ)) := Function.invFun B.action l

lemma action_solve (h : B.Grounded) (l : Module.Dual ℝ (ι → ℝ)) :
    B.action (B.solve l) = l :=
  Function.rightInverse_invFun (B.action_bijective h).2 l

lemma polar_solve (h : B.Grounded) (l : Module.Dual ℝ (ι → ℝ)) (x : ι → ℝ) :
    B.polar (B.solve l) x = l x := by rw [← action_apply, action_solve _ h]

def dualVar (l : Module.Dual ℝ (ι → ℝ)) := l (B.solve l)

lemma solve_q (h : B.Grounded) (l : Module.Dual ℝ (ι → ℝ)) :
    B.q (B.solve l) = B.dualVar l := by rw [dualVar, ← B.polar_diag, B.polar_solve h]

lemma q_nonnegative (h : B.Grounded) (x : ι → ℝ) : 0 ≤ B.q x := by
  by_cases hx : x = 0
  · simp [hx, q]
  · exact (B.q_pos h hx).le

lemma dualVar_nonneg (h : B.Grounded) (l : Module.Dual ℝ (ι → ℝ)) : 0 ≤ B.dualVar l :=
  (B.solve_q h l) ▸ B.q_nonnegative h (B.solve l)

lemma q_shift (h : B.Grounded) (l : Module.Dual ℝ (ι → ℝ)) (x : ι → ℝ) (t : ℝ) :
    B.q (x - t • B.solve l) = B.q x - 2*t*l x + t^2 * B.dualVar l := by
  rw [← B.polar_diag, ← B.action_apply, map_sub B.action, LinearMap.sub_apply,
    map_smul B.action, LinearMap.smul_apply, B.action_solve h, map_sub, map_smul, map_sub, map_smul,
    B.action_apply, B.action_apply, B.polar_symm x (B.solve l), B.polar_solve h,
    B.polar_diag, ← dualVar]
  simp only [smul_eq_mul]
  ring

/-- The same variational prescription as the continuum GaussianBox probes. -/
theorem dualVar_isLUB (h : B.Grounded) (l : Module.Dual ℝ (ι → ℝ)) :
    IsLUB {v | ∃ x : ι → ℝ, v = 2*l x - B.q x} (B.dualVar l) := by
  constructor
  · rintro y ⟨x,rfl⟩
    have hi := B.q_nonnegative h (x - (1:ℝ) • B.solve l)
    rw [B.q_shift h] at hi
    linarith
  · exact fun _ hle => hle ⟨B.solve l, by rw [B.solve_q h, dualVar]; ring⟩

def green (i j : ι) := B.solve (LinearMap.proj i) j

theorem green_symm (h : B.Grounded) (i j : ι) : B.green i j = B.green j i := by
  let f (i : ι) : Module.Dual ℝ (ι → ℝ) := LinearMap.proj i
  change f j (B.solve (f i)) = f i (B.solve (f j))
  rw [← B.polar_solve h (f j), B.polar_symm, B.polar_solve h]

def source (v : ι → ℝ) : Module.Dual ℝ (ι → ℝ) :=
  ∑ i, v i • LinearMap.proj i

lemma source_apply (v x : ι → ℝ) : source v x = ∑ i, v i * x i := by
  simp [source]

lemma solve_source (h : B.Grounded) (v : ι → ℝ) (j : ι) :
    B.solve (source v) j = ∑ i, v i * B.green i j := by
  have he : B.solve (source v) = ∑ i, v i • B.solve (LinearMap.proj i) := by
    apply (B.action_bijective h).1
    rw [B.action_solve h, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, B.action_solve h]
  rw [he, Finset.sum_apply]
  simp [green]

theorem dualVar_source (h : B.Grounded) (v : ι → ℝ) :
    B.dualVar (source v) = ∑ j, v j * ∑ i, v i * B.green i j := by
  rw [dualVar, source_apply]
  simp_rw [solve_source _ h]

/-- Completing the square, with no change of normalization. -/
lemma tilt_shift (h : B.Grounded) (ha : ∀ i, B.activity i = 0)
    (l : Module.Dual ℝ (ι → ℝ)) (t : ℝ) (x : ι → ℝ) :
    B.weight x * Real.exp (t*l x) =
      Real.exp (B.dualVar l * t^2 / 2) * B.weight (x - t • B.solve l) := by
  simp only [weight, phaseSum, ha, zero_mul, sum_const_zero, zero_sub,
    ← Real.exp_add, B.q_shift h]
  congr 1
  ring

lemma mgf_real (h : B.Grounded) (ha : ∀ i, B.activity i = 0)
    (l : Module.Dual ℝ (ι → ℝ)) (t : ℝ) :
    mgf l B.law t = Real.exp (B.dualVar l * t^2 / 2) := by
  unfold mgf
  rw [B.eval]
  simp_rw [B.tilt_shift h ha]
  rw [integral_const_mul, integral_sub_right_eq_self B.weight]
  exact mul_div_cancel_right₀ _ (B.Z_pos h).ne'

def greenVar (h : B.Grounded) (l : Module.Dual ℝ (ι → ℝ)) : ℝ≥0 :=
  ⟨B.dualVar l, B.dualVar_nonneg h l⟩

@[simp] lemma greenVar_coe (h : B.Grounded) (l : Module.Dual ℝ (ι → ℝ)) :
    (B.greenVar h l : ℝ) = B.dualVar l := rfl

lemma gaussian_mgf (h : B.Grounded) (ha : ∀ i, B.activity i = 0)
    (l : Module.Dual ℝ (ι → ℝ)) :
    mgf l B.law = mgf id (gaussianReal 0 (B.greenVar h l)) := by
  ext t
  rw [B.mgf_real h ha, mgf_id_gaussianReal]
  simp

lemma gaussian_cmgf (h : B.Grounded) (ha : ∀ i, B.activity i = 0)
    (l : Module.Dual ℝ (ι → ℝ)) :
    complexMGF l B.law =
      complexMGF id (gaussianReal 0 (B.greenVar h l)) := by
  have := B.prob h
  have he := B.gaussian_mgf h ha l
  funext z
  apply eqOn_complexMGF_of_mgf he
  change z.re ∈ interior (integrableExpSet l B.law)
  rw [integrableExpSet_eq_of_mgf he,
    show integrableExpSet id (gaussianReal 0 (B.greenVar h l)) =
        Set.univ from Set.eq_univ_of_forall (fun t => integrable_exp_mul_gaussianReal t),
    interior_univ]
  exact Set.mem_univ _

/-- The real field under the unperturbed normalized Gibbs measure has the
Gaussian dual-energy characteristic function for every real linear source. -/
theorem gaussian_characteristic (h : B.Grounded) (ha : ∀ i, B.activity i = 0)
    (l : Module.Dual ℝ (ι → ℝ)) :
    (∫ x, phase (l x) ∂B.law) = (Real.exp (-(B.dualVar l)/2) : ℂ) := by
  change complexMGF l B.law Complex.I = _
  rw [B.gaussian_cmgf h ha, complexMGF_id_gaussianReal, Complex.ofReal_exp, Complex.I_sq]
  simp

theorem gaussian_char_sites (h : B.Grounded) (ha : ∀ i, B.activity i = 0)
    (v : ι → ℝ) :
    (∫ x, phase (∑ i, v i * x i) ∂B.law) =
      (Real.exp (-(∑ j, v j * ∑ i, v i * B.green i j)/2) : ℂ) := by
  simpa only [B.dualVar_source h, source_apply] using B.gaussian_characteristic h ha (source v)

end Debye.RealBox

