import DBTour
import DBRatioEvent
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Coverage by bad-component hulls: an exponential-moment bound

The only probability assumption is a bound on simultaneous badness of
a prescribed finite set. Disjoint component *events* need not be independent.
-/
noncomputable section
open Finset MeasureTheory
namespace Debye.Cross

abbrev Animals := Finset (Finset Cell)

open scoped Classical in
def animals (E : Finset Cell) : Animals :=
  E.powerset.filter (fun C => C.Nonempty ∧ Connected C)

lemma mem_animals {C E : Finset Cell} :
    C ∈ animals E ↔ C ⊆ E ∧ C.Nonempty ∧ Connected C := by
  classical
  simp only [animals,mem_filter,mem_powerset]

lemma comp_animals {B E : Finset Cell} (h : B ⊆ E) : components B ⊆ animals E :=
  fun _ hc => mem_animals.mpr ⟨(comp_sub hc).trans h,comp_nonempty hc,comp_connected hc⟩

lemma rooted_count {T : Animals} {E : Finset Cell} {l : ℕ}
    (h : ∀ C ∈ T, Connected C ∧ C.card = l ∧ ∃ x ∈ E, x ∈ C) :
    T.card ≤ E.card * 81^l := by
  have hs : T ⊆ E.biUnion (fun x => rootedAnimals x l) := by
    intro C hc
    obtain ⟨hc',hl,x,hx,hx'⟩ := h C hc
    exact mem_biUnion.mpr ⟨x,hx,by rw [← hl]; exact hc'.tour hx'⟩
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _x ∈ E, 81^l := sum_le_sum fun x _ => rootedAnimals_bound x l
    _ = _ := by simp

lemma animals_count (E : Finset Cell) (l : ℕ) :
    ((animals E).filter (fun C => C.card = l)).card ≤ E.card * 81^l := by
  apply rooted_count
  intro C hc
  obtain ⟨h,h'⟩ := mem_filter.mp hc
  obtain ⟨hs,⟨x,hx⟩,hlt⟩ := mem_animals.mp h
  exact ⟨hlt,h',x,hs hx,hx⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Finset Cell} {p : ℝ}

structure Sparse (μ : Measure Ω) (B : Ω → Finset Cell) (p : ℝ) : Prop where
  nonneg : 0 ≤ p
  tests : ∀ P : Finset Cell → Prop, MeasurableSet {ω | P (B ω)}
  bound : ∀ C : Finset Cell, μ.real {ω | C ⊆ B ω} ≤ p^C.card

lemma Sparse.joint (h : Sparse μ B p) (J : Animals) :
    μ.real {ω | J ⊆ components (B ω)} ≤ ∏ C ∈ J, p^C.card := by
  by_cases hn : ∃ ω, J ⊆ components (B ω)
  · obtain ⟨ω,hω⟩ := hn
    have hsub : {ω | J ⊆ components (B ω)} ⊆ {ω | J.biUnion id ⊆ B ω} := by
      intro ω' hω' x hx
      obtain ⟨C,hc,hx⟩ := mem_biUnion.mp hx
      change J ⊆ components (B ω') at hω'
      exact comp_sub (hω' hc) hx
    have hcmp := h.bound (J.biUnion id)
    rw [parts_area J hω] at hcmp
    rw [Finset.prod_pow_eq_pow_sum]
    exact (measureReal_mono hsub).trans hcmp
  · have he : {ω | J ⊆ components (B ω)} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun ω hw => hn ⟨ω,hw⟩)
    rw [he,measureReal_empty]
    exact prod_nonneg fun _ _ => pow_nonneg h.nonneg _

theorem Sparse.markov (h : Sparse μ B p) {E : Finset Cell} (hE : ∀ ω, B ω ⊆ E)
    (F : Finset Cell → ℝ) (hF : ∀ C, 0 ≤ F C)
    (u : ℝ) :
    μ.real {ω | u ≤ ∑ C ∈ components (B ω), F C}
       ≤ Real.exp ((∑ C ∈ animals E, (Real.exp (F C)-1)*p^C.card) - u) := by
  let A := {ω | u ≤ ∑ C ∈ components (B ω), F C}
  let D := fun J : Animals => {ω | J ⊆ components (B ω)}
  let m := fun C => Real.exp (F C) - 1
  let a := fun J : Animals => ∏ C ∈ J, m C
  let T := (animals E).powerset
  have hA : MeasurableSet A := h.tests (fun S => u ≤ ∑ C ∈ components S, F C)
  have hD (J : Animals) : MeasurableSet (D J) := h.tests (fun S => J ⊆ components S)
  have hm (C) : 0 ≤ m C := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hF C))
  have ha (J) : 0 ≤ a J := prod_nonneg fun C _ => hm C
  have nn (J ω) : 0 ≤ a J*hit (D J) ω := mul_nonneg (ha _) (hit_pos _ _)
  have ht (ω) : Real.exp u*hit A ω ≤ ∑ J ∈ T, a J*hit (D J) ω := by
    by_cases he : ω ∈ A
    · rw [hit_mem he,mul_one]
      calc
        _ ≤ Real.exp (∑ C ∈ components (B ω), F C) := Real.exp_le_exp.mpr he
        _ = ∑ J ∈ (components (B ω)).powerset, a J := by
          rw [Real.exp_sum,← prod_one_add]
          exact prod_congr rfl fun C _ => by unfold m; ring
        _ = ∑ J ∈ (components (B ω)).powerset, a J*hit (D J) ω := by
          apply sum_congr rfl
          intro J hj
          rw [hit_mem (show ω ∈ D J from mem_powerset.mp hj),mul_one]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (powerset_mono.mpr (comp_animals (hE ω))) fun J _ _ => nn J ω
    · rw [hit_out he,mul_zero]
      exact sum_nonneg fun J _ => nn J ω
  have hi (J : Animals) (_ : J ∈ T) :
      Integrable (fun ω => a J*hit (D J) ω) μ := (hit_int (hD J)).const_mul _
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm]
  calc
    _ = ∫ ω, Real.exp u * hit A ω ∂μ := by rw [integral_const_mul,hit_prob hA]
    _ ≤ ∫ ω, ∑ J ∈ T, a J*hit (D J) ω ∂μ :=
      integral_mono ((hit_int hA).const_mul _) (integrable_finsetSum _ hi) ht
    _ = ∑ J ∈ T, a J*μ.real (D J) := by
      rw [integral_finsetSum _ hi]
      exact sum_congr rfl fun J _ => by rw [integral_const_mul,hit_prob (hD J)]
    _ ≤ ∑ J ∈ T, ∏ C ∈ J, (m C*p^C.card) := by
      apply sum_le_sum
      intro J _
      rw [prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left (h.joint J) (ha J)
    _ = ∏ C ∈ animals E, (1+m C*p^C.card) := (prod_one_add _).symm
    _ ≤ _ := by
      rw [Real.exp_sum]
      apply prod_le_prod₀
      · exact fun C _ => add_nonneg zero_le_one (mul_nonneg (hm C) (pow_nonneg h.nonneg _))
      · intro C _
        rw [add_comm]
        exact Real.add_one_le_exp _

end Debye.Cross
