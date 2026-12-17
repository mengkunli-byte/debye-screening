import DBPhaseExplicit
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace Debye.Recovery

/-- A positive quadrant at unit spacing, carrying a centered Gaussian field
whose neutral covariance is the logarithmic one, with a fixed diagonal. -/
def cloud (m:ℕ) := Set.range (grid 1 (4*m))

def LogCloud {V : Type} [MeasurableSpace V] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ:Measure V) (F:Plane → StrongDual ℝ V) (m:ℕ) (α e:ℝ) : Prop :=
  (∀ a ∈ cloud m, ∀ b ∈ cloud m, (∫ f, (F b - F a) f ∂μ) = 0) ∧
  ∀ a ∈ cloud m, ∀ b ∈ cloud m, ∀ x ∈ cloud m, ∀ y ∈ cloud m,
      cov[⇑(F b - F a), ⇑(F y - F x); μ] =
       logKernel α e 1 a x - logKernel α e 1 a y -
       (logKernel α e 1 b x - logKernel α e 1 b y)

def atPhase (u:ℝ) : ℂ := Complex.exp (u*Complex.I)

def cloudMean {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F:Plane → StrongDual ℝ V) (m:ℕ) (f:V) :=
  (∑i:Square m, F (grid 1 m i) f) / (m:ℝ)^2

def AngleForecast (α e:ℝ) : Prop :=
  ∀ ε:ℝ, 0<ε → ∀ J:ℕ, ∃ m:ℕ, 0<m ∧ (2^J:ℕ) ∣ m ∧
    ∀ {V : Type} [MeasurableSpace V] [NormedAddCommGroup V] [NormedSpace ℝ V]
      [BorelSpace V] {μ:Measure V} [IsGaussian μ]
      {F:Plane → StrongDual ℝ V}, LogCloud μ F m α e →
      ∃ P : (Square (4*m) → ℂ) → ℂ, Measurable P ∧
        (∫⁻ f, ENNReal.ofReal ‖P (fun i => atPhase (F (grid 1 _ i) f - F 0 f)) -
            atPhase (cloudMean F m f - F 0 f)‖ ∂μ) ≤ ENNReal.ofReal ε

end Debye.Recovery
