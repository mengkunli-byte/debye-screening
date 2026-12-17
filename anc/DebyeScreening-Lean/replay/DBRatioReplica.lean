import DBRatioHalf
import DBRatioKernelInt
import DBRatioLaw

/-!
# A mixed-fibre form of the two-copy argument.
The auxiliary property only compares a single integrand with its pullback
under (u,v) ↦ (c+u+v,u−v); Lebesgue and mixed counting/Lebesgue instances
come from actual changes of variables. No probabilistic order is assumed.
-/
open MeasureTheory Finset
noncomputable section
namespace Debye

def Replica {Ω : Type*} [AddCommGroup Ω] [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ F : Ω × Ω → ℝ, Measurable F → Integrable F (μ.prod μ) →
    (∀ c, KernelPSD (fun u v => F (c + u + v, u - v))) → 0 ≤ ∫ z, F z ∂μ.prod μ

theorem replica_real (ι : Type) [Fintype ι] : Replica (volume : Measure (ι → ℝ)) := by
  intro F hm hi h
  obtain ⟨J, hJ, hF⟩ := halfReal ι
  obtain ⟨hI, he⟩ := hF F hi
  change 0 ≤ ∫ z, F z
  rw [he]
  have hK : KernelPSD (fun u v => F (u + v,u - v)) := by simpa using h 0
  exact mul_nonneg hJ.le (hK.integral volume (hm.comp (by
    change Measurable (fun z : (ι → ℝ) × (ι → ℝ) => (z.1 + z.2,z.1 - z.2))
    fun_prop)) hI)

structure Aligned (ι : Type) where
  q : (ι → ℝ) → ℝ
  activity : ι → ℝ
  par : ∀ x y, q (x+y) + q (x-y) = 2 * (q x + q y)
  cont : Continuous q
  nonneg : ∀ i, 0 ≤ activity i

namespace RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι)

theorem par (x y : ι → ℝ) : B.q (x+y) + B.q (x-y) = 2 * (B.q x + B.q y) := by
  simp only [q, Pi.add_apply, Pi.sub_apply]
  rw [add_add_add_comm, add_add_add_comm (∑ i, B.mass i * (x i)^2), mul_add]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

def aligned (h : ∀ i, 0 ≤ B.activity i) : Aligned ι :=
  ⟨B.q, B.activity, B.par, B.q_cont, h⟩
end RealBox

namespace Aligned
variable {ι : Type} [Fintype ι] (A : Aligned ι)

def weight (θ x : ι → ℝ) : ℝ :=
  Real.exp ((∑ i, A.activity i * Real.cos (x i + θ i)) - A.q x / 2)

theorem pos (θ x) : 0 < A.weight θ x := Real.exp_pos _

theorem continuous (θ) : Continuous (A.weight θ) := by
  have := A.cont
  unfold weight
  fun_prop

theorem replica_psd {Ω : Type*} (Y : Ω → ι → ℝ) (θ : ι → ℝ) :
    KernelPSD (fun u v => A.weight θ (Y u + Y v) * A.weight 0 (Y u - Y v)) := by
  have hk := KernelPSD.cosine (fun u => A.q (Y u)) A.activity A.nonneg
    (fun i u => Y u i + θ i / 2) univ
  convert hk using 1
  funext u v
  simp only [weight, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, add_zero, ← Real.exp_add]
  have e : ∑ i, 2 * A.activity i * Real.cos (Y u i + θ i / 2) * Real.cos (Y v i + θ i / 2) =
      (∑ i, A.activity i * Real.cos (Y u i + Y v i + θ i)) +
      (∑ i, A.activity i * Real.cos (Y u i - Y v i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add, Real.cos_add_cos,
      show (Y u i + Y v i + θ i + (Y u i - Y v i))/2 = Y u i + θ i / 2 by ring,
      show (Y u i + Y v i + θ i - (Y u i - Y v i))/2 = Y v i + θ i / 2 by ring]
    ring
  rw [e]
  congr 1
  linarith only [A.par (Y u) (Y v)]

def increase (s : ℝ) (_hs : 0 ≤ s) (L : (ι → ℝ) →ₗ[ℝ] ℝ) : Aligned ι where
  q x := A.q x + 2*s*(L x)^2
  activity := A.activity
  par x y := by
    simp only [map_add, map_sub]
    linarith only [A.par x y]
  cont := A.cont.add (continuous_const.mul (L.continuous_of_finiteDimensional.pow 2))
  nonneg := A.nonneg

lemma increased_weight {s : ℝ} (hs : 0 ≤ s) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (θ x : ι → ℝ) :
    (A.increase s hs L).weight θ x = A.weight θ x * Real.exp (-s * (L x)^2) := by
  rw [weight, weight, ← Real.exp_add]
  congr 1
  simp only [increase]
  ring

end Aligned
lemma RealBox.aligned_weight {ι : Type} [Fintype ι] (B : RealBox ι)
    (h : ∀ i, 0 ≤ B.activity i) : (B.aligned h).weight 0 = B.weight := by
  funext x
  simp [Aligned.weight, RealBox.aligned, RealBox.weight, RealBox.phaseSum]

end Debye
