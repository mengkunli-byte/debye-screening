import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Constructions.ClosedCompactCylinders
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Extension on a product of arbitrary size

Only compactness of the individual finite bases is used. A single free
ultrafilter on the *indices of the decreasing events*, not the coordinate
set, chooses a point satisfying all finite constraints simultaneously.
This works even for uncountable collections of real probes. The resulting
measure lives on the cylinder sigma algebra.
-/
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
noncomputable section
namespace Debye.Extension
variable {ι : Type} {X : ι → Type}
  [∀ i, TopologicalSpace (X i)] [∀ i, Nonempty (X i)]

variable [∀ i, T2Space (X i)]
theorem compact_bases (I : ℕ → Finset ι) (K : ∀ n : ℕ, Set (∀ i : I n, X i))
    (hK : ∀ n, IsCompact (K n))
    (h : ∀ n : ℕ, ∃ x : (∀ i, X i), ∀ j ≤ n, (I j).restrict x ∈ K j) :
    ∃ x : (∀ i, X i), ∀ j, (I j).restrict x ∈ K j := by
  choose x hx using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ht (j : ℕ) : ∀ᶠ n in (u : Filter ℕ), (I j).restrict (x n) ∈ K j :=
    ((eventually_ge_atTop j).mono fun n hn => hx n j hn).filter_mono (Ultrafilter.of_le _)
  have hg (i : ι) : ∃ y : X i, ∀ j, i ∈ I j →
      Tendsto (fun n => x n i) (u : Filter ℕ) (𝓝 y) := by
    by_cases hJ : ∃ j, i ∈ I j
    · obtain ⟨j,hj⟩ := hJ
      let proj := fun z : ∀ i : I j, X i => z ⟨i,hj⟩
      have hp : IsCompact (proj '' K j) := (hK j).image (continuous_apply _)
      let v := u.map (fun n => x n i)
      have hv : (v : Filter (X i)) ≤ 𝓟 (proj '' K j) := by
        apply le_principal_iff.mpr
        change ∀ᶠ n in (u : Filter ℕ), x n i ∈ proj '' K j
        exact (ht j).mono fun n hn => ⟨_,hn,rfl⟩
      obtain ⟨y,_,hy⟩ := isCompact_iff_ultrafilter_le_nhds.mp hp v hv
      exact ⟨y,fun _ _ => hy⟩
    · exact ⟨Classical.arbitrary _,fun j hj => (hJ ⟨j,hj⟩).elim⟩
  choose y hy using hg
  refine ⟨y,fun j => ?_⟩
  have hs : IsClosed (K j) := (hK j).isClosed
  exact hs.mem_of_tendsto (f := fun n => (I j).restrict (x n))
    (tendsto_pi_nhds.mpr fun i => hy _ j i.property) (ht j)

variable [∀ i, MeasurableSpace (X i)] [∀ i, SecondCountableTopology (X i)]
  [∀ i, OpensMeasurableSpace (X i)]
  {P : ∀ J : Finset ι, Measure (∀ j : J, X j)}
  [∀ J, IsProbabilityMeasure (P J)] [∀ J, (P J).InnerRegularCompactLTTop]

theorem content_zero (hP : IsProjectiveMeasureFamily P)
    {s : ℕ → Set (∀ i, X i)} (hm : ∀ n, s n ∈ measurableCylinders X)
    (hs : Antitone s) (he : ⋂ n, s n = ∅) :
    Tendsto (fun n => projectiveFamilyContent hP (s n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose I A hA hform using fun n => (mem_measurableCylinders _).mp (hm n)
  choose K hKA hK htail using fun n =>
    (hA n).exists_isCompact_sdiff_lt (measure_ne_top (P (I n)) _) (hδ n).ne'
  let E (n : ℕ) := cylinder (I n) (A n \ K n)
  have hE n : E n ∈ measurableCylinders X :=
    cylinder_mem_measurableCylinders _ _ ((hA n).diff (hK n).isClosed.measurableSet)
  have hcost (n : ℕ) : projectiveFamilyContent hP (E n) ≤ δ n := by
    rw [show E n = _ from rfl,projectiveFamilyContent_cylinder hP
      ((hA n).diff (hK n).isClosed.measurableSet)]
    exact (htail n).le
  have hex : ∃ N, s N ⊆ ⋃ j ≤ N, E j := by
    by_contra! h
    obtain ⟨x,hx⟩ := compact_bases I K hK (by
      intro n
      obtain ⟨x,hx,hn⟩ := Set.not_subset.mp (h n)
      refine ⟨x,fun j hj => ?_⟩
      have hu := hs hj hx
      rw [hform j] at hu
      by_contra hv
      exact hn (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hu,hv⟩⟩))
    have hx' : x ∈ ⋂ n, s n := mem_iInter.mpr fun n => by
      rw [hform n]
      exact hKA n (hx n)
    simp [he] at hx'
  obtain ⟨N,hN⟩ := hex
  have hu : (⋃ j ≤ N, E j) ∈ measurableCylinders X := by
    simpa only [Finset.mem_range_succ_iff] using
      isSetRing_measurableCylinders.biUnion_mem (Finset.range (N+1))
        (s:=E) (fun i _ => hE i)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (projectiveFamilyContent_mono hP (hm n) hu ((hs hn).trans hN)).trans
    ((projectiveFamilyContent_iUnion_le hP hE N).trans
      ((Finset.sum_le_sum fun i _ => hcost i).trans ((ENNReal.sum_le_tsum _).trans hsmall.le)))

theorem extension (hP : IsProjectiveMeasureFamily P) :
    ∃ μ : Measure (∀ i, X i), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P := by
  have hs : (projectiveFamilyContent hP).IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum
      isSetRing_measurableCylinders (fun _ h hU h' => ?_)
    exact addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders
      (projectiveFamilyContent hP) (fun s _ => projectiveFamilyContent_ne_top _)
      (fun _ => content_zero hP) h hU h'
  let μ := (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.ge hs
  have hp : IsProjectiveLimit μ P := by
    intro I
    ext s h
    rw [Measure.map_apply (Finset.measurable_restrict I) h,show μ = _ from rfl,
      AddContent.measure_eq,← cylinder,projectiveFamilyContent_cylinder hP h]
    · exact generateFrom_measurableCylinders.symm
    · exact cylinder_mem_measurableCylinders _ _ h
  exact ⟨μ,hp.isProbabilityMeasure,hp⟩

end Debye.Extension

#print axioms Debye.Extension.extension
