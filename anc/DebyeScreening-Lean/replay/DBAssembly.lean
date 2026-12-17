import DBScaleRoot
import DBPressureFinal
import DBOracleBulk
import DBZoneCost

/-!
# Current root reduction, NOT a proof of ScreeningTarget
The first declaration contains no unsupplied analytic hypotheses.
The remaining implication isolates the unresolved analytic steps, including
the noisy Gaussian estimation problem in the disordered pinning argument.
No theorem is registered as an instance of the final input proposition.
-/
open MeasureTheory Filter
noncomputable section
namespace Debye
open Grid Cross
variable {d z C : ℝ} {ν : Family} {Z : Partitions}

theorem finiteFamily.marks (h : finiteFamily d z ν Z)
    (hd : 0 < d) (hd1 : d < 1) (hz : 0 < z) : Marks.Data ν :=
  h.data hd hd1 hz (h.single_gap hd hd1 hz)

theorem infinite_law (hd : 0 < d) (hd1 : d < 1) (hz : 0 < z) (hC : 0 < C)
    (hχ : Grid.NeutralChi d z (renorm d) C) :
    ∃ μ : Law, IsProbabilityMeasure μ ∧ HasVertexExp μ ∧ RealLinear μ ∧
      Susceptible μ ∧ EuclideanLaw μ ∧ OS.RP μ ∧
      ∀ ν Z, finiteFamily d z ν Z → identification d z ν Z ∧ AllLimits ν μ := by
  obtain ⟨ν,Z,hf,_,hi,hu⟩ := finite_theorem hd hd1 hz
  obtain ⟨μ,hm,he,hl,hs,hw,hp,hv⟩ :=
    hf.lift hd hd1 hz (hf.single_gap hd hd1 hz) hC hχ
  refine ⟨μ,hm,he,hl,hs,hw,hp,?_⟩
  intro ν' Z' h
  obtain ⟨rfl,rfl⟩ := hu ν' Z' h
  exact ⟨hi,hv⟩

theorem screening_of_two
    (neutral : ∀ {d z : ℝ}, 0 < d → d < 1 → 0 < z → ∃ C, 0 < C ∧ NeutralChi d z (renorm d) C)
    (path : ∀ {d : ℝ}, 0 < d → d < 1 → ∃ c, 0 < c ∧ ConnectionDecay d 1 (renorm d) c) :
    ScreeningTarget :=
  screening_of_three (fun hd hd1 _ _ hf => hf.single_gap hd hd1 zero_lt_one) neutral path

def Estimable (d z : ℝ) : Prop :=
  ∃ (d₀ C : ℝ) (h₀ : 0 < d₀), d < d₀ ∧ d₀ < 1 ∧ 0 ≤ C ∧
    Predict d h₀ (targetVariance d d₀ z (renorm d)) C

theorem Estimable.control (h : Estimable d z) (hd : 0 < d) (hz : 0 < z) :
    ∃ C, 0 < C ∧ NeutralChi d z (renorm d) C ∧ AngleRisk d z (renorm d) ∧
      GridChi d z (renorm d) (2*C) := by
  obtain ⟨d₀,C,_,h₀,h₁,hC,h⟩ := h
  exact ⟨foldFactor d C,by unfold foldFactor stiffness;positivity,
    Predict.bulk hd h₀ h₁ hz hC h⟩

theorem screening_of_five
    (predict : ∀ {d z : ℝ}, 0 < d → d < 1 → 0 < z → Estimable d z)
    (weak : ∀ {d : ℝ}, 0 < d → d < 1 → WeakMass d 1 (renorm d))
    (pot : ∀ {d : ℝ}, 0 < d → d < 1 → ∃ M, 0 < M ∧ PotCompare d 1 (renorm d) M)
    (corridor : ∀ {d : ℝ}, 0 < d → d < 1 → ∃ A, 0 ≤ A ∧ PositiveCompare d 1 (renorm d) A)
    (wall : ∀ {d : ℝ}, 0 < d → d < 1 → ∃ t K L C, 0 < t ∧ 0 < K ∧
      0 < L ∧ 0 ≤ C ∧ Cordon.WallLimit d 1 (renorm d) t K L C) :
    ScreeningTarget := by
  apply screening_of_two
  · intro d z hd hd1 hz
    obtain ⟨C,hC,h,_,_⟩ := (predict hd hd1 hz).control hd hz
    exact ⟨C,hC,h⟩
  intro d hd hd1
  obtain ⟨B,hB,hχ,ha,hD⟩ := (predict hd hd1 zero_lt_one).control hd zero_lt_one
  obtain ⟨M,hM,hp⟩ := pot hd hd1
  obtain ⟨A,hA,hr⟩ := corridor hd hd1
  obtain ⟨t,K,L,C,ht,hk,hl,hC,hw⟩ := wall hd hd1
  exact hw.decay hd hD hχ hB.le ha (weak hd hd1) hp hM hr hA ht hk hl hC

end Debye
#print axioms Debye.finiteFamily.marks
#print axioms Debye.infinite_law
#print axioms Debye.screening_of_two
#print axioms Debye.screening_of_five
