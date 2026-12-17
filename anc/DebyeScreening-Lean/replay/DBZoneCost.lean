import DBZoneTilt

/-!
# A deterministic Gaussian and partition-function criterion

No lower bound on a connection event appears in this input. Only
moments of linear statistics of the pinned Gaussian field and a
two-sided cosine partition-function ratio are used.
-/
open MeasureTheory Finset Filter
open scoped Classical
noncomputable section
namespace Debye.Cross.Cordon
open Grid RealBox

variable {m N : ℕ} {b : Bool} {x : Cell} {d : Dir} {t L K : ℝ}
    {B : RealBox (Site m)}

namespace Zone

structure Budget (Z : Zone m b N x d) (B : RealBox (Site m)) (t K L : ℝ) : Prop where
  int : Integrable Z.charge (B.emptyAct.pinned Z.I)
  sq : Integrable (fun u => Z.charge u ^ 2) (B.emptyAct.pinned Z.I)
  second : 3*t^2 ≤ ∫ u, Z.charge u ∂B.emptyAct.pinned Z.I
  fourth : (∫ u, Z.charge u^2 ∂B.emptyAct.pinned Z.I) ≤ K*t^4
  osc : B.Reciprocal Z.I L

variable {Z : Zone m b N x d}

lemma Budget.zero_lower (w : Z.Budget B t K L)
    (h : B.Grounded) (he : B.bonds ⊆ Grid.bonds m) (hk : 0 < K) (ht : 0 < t) :
    1/K ≤ ∫ u,Z.test B.emptyAct t u ∂B.emptyAct.pinned Z.I := by
  let G := B.emptyAct
  let μ := G.pinned Z.I
  have : IsProbabilityMeasure μ := G.pinned_prob Z.I h
  let f := Z.test G t
  have hf := (Z.test_cont G t).measurable
  have hm u : |f u| ≤ 1 := by
    rw [abs_of_nonneg (Z.test_bounds (B:=G) h t u).1]
    exact (Z.test_bounds (B:=G) h t u).2
  have hi : Integrable f μ := (integrable_const (1:ℝ)).mono'
    hf.aestronglyMeasurable (ae_of_all _ fun u => (Real.norm_eq_abs _).le.trans (hm u))
  have hj : Integrable (fun u => Z.charge u * f u) μ :=
    bounded_product w.int hf hm
  have hh : (∫ u,Z.charge u - Z.charge u * f u ∂μ) ≤ 2*t^2 := by
    simp_rw [←mul_one_sub]
    exact Z.residual (B:=G) h he ht
  rw [integral_sub w.int hj] at hh
  have he' : 3*t^2 ≤ ∫ u, Z.charge u ∂μ := w.second
  have hl : t^2 ≤ ∫ u, Z.charge u * f u ∂μ := by linarith only [hh,he']
  have hz : (∫ u,Z.charge u * f u ∂μ)^2 ≤ (∫ u,f u ∂μ)*(K*t^4) := by
    apply int_quad hj hi w.sq (by positivity) w.fourth
    intro r s u
    obtain ⟨hu,hu'⟩ := Z.test_bounds (B:=G) h t u
    change 0 ≤ f u at hu
    change f u ≤ 1 at hu'
    linarith only [mul_nonneg hu (sq_nonneg (s-r*Z.charge u)),
      mul_le_of_le_one_right (show 0 ≤ r^2*Z.charge u^2 by positivity) hu']
  change 1/K ≤ ∫ u,f u ∂μ
  rw [div_le_iff₀ hk]
  apply le_of_mul_le_mul_right _ (show 0 < t^4 by positivity)
  linarith only [hz,pow_le_pow_left₀ (sq_nonneg t) hl 2]

theorem Budget.prob (w : Z.Budget B t K L)
    (h : B.Grounded) (he : B.bonds ⊆ Grid.bonds m) (hk : 0 < K) (hl : 0 < L)
    (ht : 0 < t) :
    (1/K)^2/L ≤ B.absolute.real (success m b N x d t) := by
  apply le_trans _ (Z.extend_le h)
  rw [div_le_iff₀ hl,mul_comm]
  exact le_trans (pow_le_pow_left₀ (by positivity) (w.zero_lower h he hk ht) 2)
    (B.pin_transfer Z.I h w.osc (Z.test_cont B t).measurable (Z.test_bounds h t))

end Zone

structure WallInputs (B : RealBox (Site m)) (b : Bool) (N : ℕ) (E : Finset Cell)
    (t K L C : ℝ) : Prop where
  onWall : ∀ x ∈ E, ∀ d, ∃ Z : Zone m b N x d, Z.Budget B (area N t) K L
  upper : ∀ I ⊆ E, (∫ v, (∑ i ∈ patches m b N I, v i)^2 ∂B.law) ≤
    C*(N:ℝ)^2 * (patches m b N I).card

lemma WallInputs.inputs {E : Finset Cell} {C : ℝ}
    (hw : WallInputs B b N E t K L C)
    (h : B.Grounded) (he : B.bonds ⊆ Grid.bonds m) (hN : 0 < N)
    (ht : 0 < t) (hk : 0 < K) (hl : 0 < L) :
    Inputs B b N E t ((1/K)^2/L) C := by
  refine ⟨?_,hw.upper⟩
  intro x hx d
  obtain ⟨Z,hZ⟩ := hw.onWall x hx d
  exact hZ.prob h he hk hl (by unfold area; positivity)

def WallLimit (β z bK t K L C : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ J : ℕ,
    ∀ᶠ r in (atTop : Filter ℕ), ∀ᶠ N in (atTop : Filter ℕ), ∀ b : Bool,
      WallInputs (massive β z bK (4*r) N) b N (unitZone (4*r)) t K L C ∧
      ∀ D, Eligible (unitZone (4*r)) η r J D →
         WallInputs (cutBox (massive β z bK (4*r) N) b N D) b N
           (stripCells (side (4*r*N)) b N η D) t K L C

variable {β z bK C : ℝ}

theorem WallLimit.corridor (w : WallLimit β z bK t K L C) (hd : 0 < β)
    (ht : 0 < t) (hk : 0 < K) (hl : 0 < L) :
    CorridorLimit β z bK t ((1/K)^2/L) C := by
  intro η hη J
  filter_upwards [w η hη J,eventually_gt_atTop 0] with r hh hr
  filter_upwards [hh,eventually_gt_atTop 0] with N hh hN
  intro b
  exact ⟨(hh b).1.inputs (warm hd (by positivity) hN) (Subset.refl _) hN ht hk hl,
    fun D hD => ((hh b).2 D hD).inputs (cut_warm hd (by positivity) hN)
      (filter_subset _ _) hN ht hk hl⟩

theorem WallLimit.decay {L₁ L₂ M A : ℝ} (w : WallLimit β z bK t K L C)
    (hd : 0 < β) (hD : GridChi β z bK L₁)
    (hχ : Grid.NeutralChi β z bK L₂) (hL₂ : 0 ≤ L₂)
    (ha : Grid.AngleRisk β z bK) (hw : WeakMass β z bK)
    (hp : PotCompare β z bK M) (hM : 0 < M)
    (hr : PositiveCompare β z bK A) (hA : 0 ≤ A)
    (ht : 0 < t) (hk : 0 < K) (hl : 0 < L) (hC : 0 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ConnectionDecay β z bK ρ :=
  mesh_decay hd hD hχ hL₂ ha hw hp hM hr hA (w.corridor hd ht hk hl)
    ht (by positivity) hC

end Debye.Cross.Cordon
