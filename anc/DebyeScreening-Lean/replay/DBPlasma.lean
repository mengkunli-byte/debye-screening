import DBPlasmaTilt

/-! Algebraic identification of the P partition and its first and second
factorial insertion formulas, from untilted charged moments and exponential
integrability. No law of the tilted observables is assumed. -/

open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye

namespace Plasma
variable {d z Z : ℝ} {q : Square} {μ ν : Law}

lemma Bare.series_one (h : Bare d q μ) (hs : DoubleTilt μ q z ν Z) (s : Bool) (w : Weight) :
    HasSum (fun k => weight z k * ∫ x in config q k, marked s w x * density d k x)
      ((Z:ℂ) * half z * ∫ a, Vertex w s a ∂ν) := by
  rw [mul_comm (Z:ℂ),mul_assoc]
  refine (carries_one q s w).shifted h (hs.single s w) (half z) ?_ ?_
  · intro k hk
    have he : k = 0 := by cases s <;> simp [plus,minus] at hk <;> omega
    rw [h.single, he]
    simp
  · intro k hk
    have he : 0 < k := by cases s <;> simp [plus,minus] at hk <;> omega
    rw [h.single, ← mul_assoc, coef_one z s k he, mul_assoc]

lemma Bare.series_two (h : Bare d q μ) (hs : DoubleTilt μ q z ν Z)
    (s t : Bool) (w u : Weight) (hw : Disjoint (Function.support w) (Function.support u)) :
    HasSum (fun k => weight z k *
      ∫ x in config q k, marked s w x * marked t u x * density d k x)
        ((Z:ℂ) * (half z)^2 * ∫ a, Vertex w s a * Vertex u t a ∂ν) := by
  rw [mul_comm (Z:ℂ),mul_assoc]
  refine ((carries_one q s w).add t u).shifted h (hs.double s t w u) (half z ^ 2) ?_ ?_
  · intro k hk
    have he : k = 0 ∨ (k - if s = t then 1 else 0 : ℕ) = 0 := by
      cases s <;> cases t <;> simp [plus,minus] at hk ⊢ <;> omega
    rw [h.double s t w u hw]
    rcases he with h0|h0
    · simp [h0]
    · rw [h0]; simp
  · intro k hk
    rw [h.double s t w u hw, ← mul_assoc, ← mul_assoc, coef_two z s t k hk, mul_assoc]

theorem Bare.identify [IsProbabilityMeasure ν] (h : Bare d q μ) (hs : DoubleTilt μ q z ν Z) :
    Normalizer d z q Z ∧ insertion d z q ν Z := by
  refine ⟨h.normal Z hs.blank, ?_⟩
  intro s t w u hw
  exact ⟨h.marked2_int s t w u,h.marked_int s w,h.series_two hs s t w u hw,h.series_one hs s w⟩

end Plasma

/-- Untilted input for the plane convention. Only the raw Gaussian
experiment and its circle limit enter here; neither activity nor any
tilted moment, pressure limit or decay hypothesis is part of the input. -/
def PlaneMoments (d : ℝ) : Prop :=
  ∀ (q : Square) (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω)
    (X : Ω → Probe → ℝ) (V : Ω → Weight → ℂ),
    GaussianBox .P q d ρ X → VertexLimit q d ρ X V →
    HasVertexExp (ρ.map (rawSample X V)) ∧ Plasma.Bare d q (ρ.map (rawSample X V))

theorem identification_of {d z : ℝ} {ν : Family} {Z : Partitions}
    (hz : 0 < z) (hf : finiteFamily d z ν Z) (hm : PlaneMoments d) :
    identification d z ν Z := by
  intro q
  have h := hf .P q
  have hp : IsProbabilityMeasure (ν .P q) := h.normalized.2
  obtain ⟨Ω,m,ρ,X,V,hX,hV,hint,hZ,hν⟩ := h
  obtain ⟨hc,hB⟩ := hm q Ω m ρ X V hX hV
  refine hB.identify ?_
  rw [hZ,hν]
  exact Plasma.doubleTilt_of_raw hz hX hV hint hc

end Debye

#print axioms Debye.identification_of
#print axioms Debye.Plasma.Bare.identify
