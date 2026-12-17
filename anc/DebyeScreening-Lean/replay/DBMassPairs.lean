import DBPatchCount
import DBGateCost

/-! A local lower bound and the field susceptibility pay for every
ordered pair in the dyadic path argument. There is no input bound on
the probability of a long connection. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical
namespace Debye.Cross.Cordon
open Grid RealBox

variable {m N : ℕ} {b : Bool} {x y : Cell} {t c C : ℝ} {B : RealBox (Site m)}
    {E : Finset Cell}

def area (N : ℕ) (t : ℝ) := t*(N:ℝ)^2
def cost (t c C : ℝ) := 81 + 169^3*C/(t^2*(c^4)^2)

lemma cost_nonneg (ht : 0 < t) (hc : 0 < c) (hC : 0 ≤ C) : 0 ≤ cost t c C := by
  unfold cost
  positivity

lemma soft_bound (h : B.Grounded) (he : B.bonds ⊆ Grid.bonds m)
    (hN : 0 < N) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hx : LocalTest B b N x t c) (hy : LocalTest B b N y t c) :
    t^2*(c^4)^2*B.probConnect (projectFlag b N x) (projectFlag b N y) ≤
      t^2*(c^4)^2*(if localTo 4 x y then (1:ℝ) else 0) +
      ∑ i ∈ patch m b N x, ∑ j ∈ patch m b N y, kernel B i j := by
  by_cases hf : localTo 4 x y
  · rw [ite_eq_left hf]
    have := B.absolute_prob h
    apply le_add_of_le_of_nonneg
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (linked_le h he).trans
        ((measureReal_mono (Set.subset_univ _)).trans (by simp))
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => kernel_pos h _ _
  · rw [ite_eq_right hf,mul_zero,zero_add]
    exact pair_comparison h he hN ht hc hx hy hf

lemma few_near (I : Finset Cell) :
    (∑ x ∈ I, ∑ y ∈ I, if localTo 4 x y then (1:ℝ) else 0) ≤ 81*I.card := by
  calc
    _ ≤ ∑ _x ∈ I, (81:ℝ) := by
      apply sum_le_sum
      intro x _
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast near_count I x 4
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

structure Inputs (B : RealBox (Site m)) (b : Bool) (N : ℕ) (E : Finset Cell)
    (t c C : ℝ) : Prop where
  lower : ∀ x ∈ E, LocalTest B b N x (area N t) c
  /-- No susceptibility is required on the isolated, unused vertices of
  a cut box, where a uniform estimate would in fact be false. -/
  upper : ∀ I ⊆ E, (∫ v, (∑ i ∈ patches m b N I, v i)^2 ∂B.law) ≤
    C*(N:ℝ)^2 * (patches m b N I).card

theorem Inputs.pairs (hi : Inputs B b N E t c C)
    (h : B.Grounded) (he : B.bonds ⊆ Grid.bonds m)
    (hN : 0 < N) (ht : 0 < t) (hc : 0 < c) (hC : 0 ≤ C) :
    Pairs B b N E (cost t c C) := by
  intro I hI
  let v := (area N t)^2*(c^4)^2
  have hp : 0 < area N t := by unfold area; positivity
  have hv : 0 < v := by unfold v; positivity
  apply le_of_mul_le_mul_left _ hv
  rw [mul_sum]
  calc
    _ ≤ ∑ x ∈ I, ∑ y ∈ I, (v*(if localTo 4 x y then (1:ℝ) else 0) +
          ∑ i ∈ patch m b N x, ∑ j ∈ patch m b N y, kernel B i j) := by
      refine sum_le_sum fun x hx => ?_
      rw [mul_sum]
      exact sum_le_sum fun y hy => soft_bound h he hN hp.le hc.le
        (hi.lower x (hI hx)) (hi.lower y (hI hy))
    _ ≤ v*(81*I.card) + 169*(169*(C*N^2*(I.card*(169*N^2)))) := by
      simp_rw [sum_add_distrib,←mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left (few_near I) hv.le) ?_
      apply (double_overlap b N I (kernel B) (kernel_pos h)).trans
      rw [kernel_sum h]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((hi.upper I hI).trans (mul_le_mul_of_nonneg_left (patches_card hN b I)
         (by positivity))) (by norm_num)) (by norm_num)
    _ = _ := by
      unfold cost v area
      field_simp

def CorridorLimit (β z bK t c C : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ L : ℕ,
    ∀ᶠ r in (atTop : Filter ℕ), ∀ᶠ N in (atTop : Filter ℕ), ∀ b : Bool,
      Inputs (massive β z bK (4*r) N) b N (unitZone (4*r)) t c C ∧
      ∀ D, Eligible (unitZone (4*r)) η r L D →
         Inputs (cutBox (massive β z bK (4*r) N) b N D) b N
           (stripCells (side (4*r*N)) b N η D) t c C

variable {β z bK K L M A : ℝ}

theorem CorridorLimit.pairs (h : CorridorLimit β z bK t c C)
    (hd : 0 < β) (ht : 0 < t) (hc : 0 < c) (hC : 0 ≤ C) :
    PairLimit β z bK (cost t c C) := by
  intro η hη J
  filter_upwards [h η hη J,eventually_gt_atTop 0] with r hh hr
  filter_upwards [hh,eventually_gt_atTop 0] with N hh hN
  intro b
  exact ⟨(hh b).1.pairs (warm hd (by positivity) hN) (Subset.refl _) hN ht hc hC,
    fun D hD => ((hh b).2 D hD).pairs (cut_warm hd (by positivity) hN)
      (filter_subset _ _) hN ht hc hC⟩

theorem mesh_decay (hd : 0 < β) (hD : GridChi β z bK L)
    (hχ : Grid.NeutralChi β z bK M) (hM : 0 ≤ M)
    (ha : Grid.AngleRisk β z bK) (hw : WeakMass β z bK)
    (hp : PotCompare β z bK K) (hK : 0 < K)
    (hr : PositiveCompare β z bK A) (hA : 0 ≤ A)
    (h : CorridorLimit β z bK t c C)
    (ht : 0 < t) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ConnectionDecay β z bK ρ :=
  screening_of_analytic_inputs hd hD hχ hM ha hw hp hK
    (hr.thin (h.pairs hd ht hc hC) hd) (cost_nonneg ht hc hC) hA

end Debye.Cross.Cordon
