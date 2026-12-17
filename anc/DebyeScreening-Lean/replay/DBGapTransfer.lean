import DBComplex
import DBTranslation
import DBOSCompletion

/-!
The OS gap follows from mixing of bounded real cylinders on **each fixed
box size**, not just from unit-pair mixing. The bound on the prefactor
may depend on the radius, but the rate does not. All four limits (mesh,
volume, large horizontal separation, closure in Hilbert norm) are distinct.
-/
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Debye

variable {μ : Law} {c d z bK : ℝ} {ν : Square → Law}

def FixedWindows (μ : Law) (c : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ (q r : Square) (D : ℝ), q.radius = R → r.radius = R → Separated q r D →
      OnBoxes μ q r (C * Real.exp (-c*D))

def MeshMix (d z bK c : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ (q r : Square) (D : ℝ), q.radius = R → r.radius = R → Separated q r D →
      MeshBudget d z bK q r (C * Real.exp (-c*D))

theorem MeshD.mixing [IsProbabilityMeasure μ] (hv : MeshD d z bK ν) (h : Joint .D ν μ)
    (hm : MeshMix d z bK c) : FixedWindows μ c := by
  intro R hR
  obtain ⟨C,hC,hb⟩ := hm R hR
  exact ⟨C,hC,fun q r D hq hr hD => hv.onBoxes h q r _ (hb q r D hq hr hD)⟩

theorem FixedWindows.unit [IsProbabilityMeasure μ] (h : FixedWindows μ c) :
    ObservableDecay μ c := by
  obtain ⟨C,hC,hb⟩ := h (1/2) (by norm_num)
  exact observable_of_boxes hC fun q r D hD => hb q r D hD.1 hD.2.1 hD.2.2.2

def tube (R : ℝ) (hR : 0 < R) (t : ℝ) : Square := ⟨(0,t), R, hR⟩

theorem tube_sep (R : ℝ) (hR : 0 < R) (t : ℝ) :
    Separated (tube R hR 0) (tube R hR t) (t-2*R) := by
  intro x hx y hy
  have hx' : |x.2| ≤ R := by
    simpa [tube,Square.closed,Prod.norm_def] using
      (show ‖x.2 - (0:ℝ)‖ ≤ R from (le_max_right _ _).trans hx)
  have hy' : |y.2-t| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (le_max_right _ _).trans hy
  have hs : |x.2-y.2| ≤ sep x y := by
    unfold sep
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  linarith [neg_le_abs (x.2-y.2),le_abs_self x.2, neg_le_abs (y.2-t)]

theorem OS.Cylinder.loc {F : OS.Functional} (hf : OS.Cylinder F) :
    ∃ R : ℝ, ∃ hR : 0 < R,
      IsLocal (tube R hR 0) (fun a => conj (F (OS.reflect a.1))) ∧
      ∀ t, IsLocal (tube R hR t) (fun a => F (OS.shift t a.1)) := by
  obtain ⟨I,hI,p,g,_,hg,_,e⟩ := hf
  let _ := Fintype.ofFinite I
  have hK : IsCompact (⋃ i, tsupport (p i).1) := isCompact_iUnion (fun i => (p i).2.2)
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  let R := max B 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hs (i : I) (x : Plane) (hx : ¬ ‖x‖ ≤ R) : (p i).1 x = 0 := by
    by_contra hn
    exact hx ((hB _ (Set.mem_iUnion.mpr ⟨i,subset_tsupport _ hn⟩)).trans (le_max_left _ _))
  have ht (i : I) (t : ℝ) : Test.localTo (OS.up t (p i)) (tube R hR t) := by
    intro x hx
    apply hs
    simpa [Square.closed,tube,Prod.norm_def] using hx
  have hr (i : I) : Test.localTo (OS.flipTest (p i)) (tube R hR 0) := by
    intro x hx
    apply hs
    simpa [Square.closed,tube,Prod.norm_def] using hx
  refine ⟨R,hR,?_,?_⟩
  · simp only [IsLocal,e]
    let _ : MeasurableSpace Sample := obsSpace (boxLocal (tube R hR 0))
    exact Complex.continuous_conj.measurable.comp (hg.measurable.comp
      (Measurable.of_eval fun i => box_obs_eval _ ⟨_,hr i⟩))
  · intro t
    simp only [IsLocal,e]
    let _ : MeasurableSpace Sample := obsSpace (boxLocal (tube R hR t))
    exact hg.measurable.comp (Measurable.of_eval fun i => box_obs_eval _ ⟨_,ht i t⟩)

theorem OS.Stationary.zero_mean (hs : OS.Stationary μ) {F : OS.Functional}
    (hf : OS.Cylinder F) (h0 : (∫ a, F a.1 ∂μ) = 0) (t : ℝ) :
    (∫ a, F (OS.shift t a.1) ∂μ) = 0 := by
  have h₁ : Measurable (fun a : Sample => OS.shift t a.1) :=
    (OS.measurable_shift t).comp measurable_fst
  rw [← integral_map h₁.aemeasurable hf.measurable.aestronglyMeasurable, hs t,
    integral_map measurable_fst.aemeasurable hf.measurable.aestronglyMeasurable]
  exact h0

theorem FixedWindows.gap [IsProbabilityMeasure μ] (h : FixedWindows μ c) (hp : OS.RP μ)
    (hs : OS.Stationary μ) : DiagonalGap μ c := by
  apply OS.diagonal_of_RP hp hs
  intro F hf h0
  obtain ⟨R,hR,hl,hr⟩ := hf.loc
  obtain ⟨C,_,hb⟩ := h R hR
  obtain ⟨M,hM⟩ := hf.bdd
  have hm := (norm_nonneg _).trans (hM 0)
  refine ⟨4*C*Real.exp (2*c*R)*M*M,?_⟩
  intro t _
  have H := (hb _ _ _ rfl rfl (tube_sep R hR t)).complex hm hm hl (hr t)
    (fun a => by rw [Complex.norm_conj]; apply hM) (fun a => hM _)
  rw [ccov,hs.zero_mean hf h0 t,mul_zero,sub_zero] at H
  refine H.trans_eq ?_
  rw [show -c * (t-2*R) = 2*c*R + -c*t by ring, Real.exp_add]
  ring

/-- What is left to prove on the mesh is stated on bounded cylinders,
without postulating the existence of any infinite-volume Hilbert object. -/
theorem MeshD.spectral [∀ q, IsProbabilityMeasure (ν q)] [IsProbabilityMeasure μ]
    (hv : MeshD d z bK ν) (hd : 0 < d) (h : Joint .D ν μ)
    (hc : 0 < c) (he : EuclideanLaw μ) (hl : RealLinear μ) (hχ : Susceptible μ)
    (hm : MeshMix d z bK c) :
    OS.RP μ ∧ ObservableDecay μ c ∧ DiagonalGap μ c ∧ OS.HilbertGap μ c := by
  have hp := hv.reflection hd h
  have hf := hv.mixing h hm
  have hs := he.stationary
  have hg := hf.gap hp hs
  exact ⟨hp,hf.unit,hg,OS.hilbert_of_law hp hs hc (hχ.continuous_bracket hl) hg⟩

end Debye

#print axioms Debye.MeshD.spectral
