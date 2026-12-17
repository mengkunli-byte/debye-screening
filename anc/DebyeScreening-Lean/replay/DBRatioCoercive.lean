import DBRatioRisk
import DBRatioMixed
import DBRSDRadial

/-!
# Proper mixed fibres

The only nondegeneracy needed is strict positivity of the quadratic
energy on the real span of the lattice directions and the unobserved
variables. Both exact observations and extra Gaussian noise are allowed.
-/
open MeasureTheory Finset
noncomputable section
namespace Debye

private lemma rayleigh {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q g : E → ℝ) (hq : Continuous q) (hg : Continuous g)
    (hq' : ∀ t : ℝ, ∀ x, q (t • x) = t^2 * q x)
    (hg' : ∀ t : ℝ, ∀ x, g (t • x) = t^2 * g x)
    (hp : ∀ x, x ≠ 0 → 0 < q x) (hn : ∀ x, 0 ≤ g x) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, a * g x ≤ q x := by
  let S := Metric.sphere (0 : E) 1
  have hc : IsCompact S := isCompact_sphere _ _
  have hnz (x : E) (h : x ∈ S) : x ≠ 0 := by
    rintro rfl
    simp [S] at h
  have h0 : g 0 = 0 := by simpa using hg' 0 0
  have h1 : q 0 = 0 := by simpa using hq' 0 0
  have scale (x : E) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  by_cases hS : S.Nonempty
  · let f (x : E) := q x / (g x + q x)
    have hf (x : E) (h : x ∈ S) : 0 < g x + q x :=
      add_pos_of_nonneg_of_pos (hn x) (hp x (hnz x h))
    have hfc : ContinuousOn f S :=
      hq.continuousOn.div (hg.add hq).continuousOn (fun x h => (hf x h).ne')
    obtain ⟨y, hy, hmin⟩ := hc.exists_isMinOn hS hfc
    have hfy : 0 < f y := div_pos (hp _ (hnz _ hy)) (hf _ hy)
    refine ⟨f y, hfy, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, h0, h1]
    have he := scale x hx
    have hb := (le_div_iff₀ (hf _ he)).mp (hmin he)
    rw [hg', hq'] at hb
    have ha := mul_nonneg hfy.le (mul_nonneg (sq_nonneg ‖x‖⁻¹) (hp _ hx).le)
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero
      (inv_ne_zero (norm_ne_zero_iff.mpr hx)))
    linarith only [hb,ha]
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x = 0 := by by_contra hx; exact hS ⟨_, scale x hx⟩
    simp [hx, h0,h1]

abbrev Latent (κ ι : Type) := (κ → ℤ) × (ι → ℝ)
abbrev LatentSpan (κ ι : Type) := (κ → ℝ) × (ι → ℝ)

namespace Aligned
open RealBox
variable {κ ι α : Type} [Fintype κ] [Fintype ι] [Fintype α]
variable (A : Aligned α) (T : LatentSpan κ ι →ₗ[ℝ] (α → ℝ))

def along : Latent κ ι →+ (α → ℝ) where
  toFun x := T ((fun i => (x.1 i : ℝ)), x.2)
  map_zero' := by simp [show (fun _ : κ => (0 : ℝ)) = 0 from rfl]; exact map_zero T
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext i <;> simp

structure Proper : Prop where
  hom : ∀ t : ℝ, ∀ x, A.q (t • x) = t^2 * A.q x
  nonneg : ∀ x, 0 ≤ A.q x
  pos : ∀ x, x ≠ 0 → 0 < A.q (T x)

lemma along_meas : Measurable (along T) := by
  have hm : Measurable (fun x : Latent κ ι => ((fun i => (x.1 i : ℝ)),x.2)) := by
    apply Measurable.prodMk _ measurable_snd
    apply Measurable.of_eval
    intro i
    exact (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      ((measurable_pi_apply i).comp measurable_fst)
  exact T.continuous_of_finiteDimensional.measurable.comp hm

theorem Proper.dom (h : A.Proper T) (L : (α → ℝ) →ₗ[ℝ] ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : LatentSpan κ ι,
      c * (sqnorm x.1 + sqnorm x.2 + (L (T x))^2) ≤ A.q (T x) := by
  have ht := T.continuous_of_finiteDimensional
  have hl := L.continuous_of_finiteDimensional
  apply rayleigh (fun x => A.q (T x)) _ (A.cont.comp ht)
  · unfold sqnorm; fun_prop
  · intro t x; rw [map_smul, h.hom]
  · intro t x
    simp only [Prod.smul_fst, Prod.smul_snd, sqnorm_smul, map_smul, smul_eq_mul]
    ring
  · exact h.pos
  · exact fun x => add_nonneg (add_nonneg (sqnorm_nonneg _) (sqnorm_nonneg _)) (sq_nonneg _)

end Aligned
end Debye
