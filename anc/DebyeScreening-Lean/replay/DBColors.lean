import DBSparseBudget

/-!
# From separated boxes to simultaneous sparse tests

Residues of the coarse cell indices modulo 50 distinguish squares with
enlargement radius 24 coarse cells, including corner contacts.
-/

open MeasureTheory Finset
noncomputable section
namespace Debye.Cross

abbrev Ink := Fin 50 × Fin 50
def ink (x : Cell) : Ink :=
  (⟨x.1 % 50, Nat.mod_lt _ (by decide)⟩,⟨x.2 % 50,Nat.mod_lt _ (by decide)⟩)
def far (x y : Cell) :=
  x.1 + 50 ≤ y.1 ∨ y.1+50 ≤ x.1 ∨ x.2+50 ≤ y.2 ∨ y.2+50 ≤ x.2

lemma ink_far {x y : Cell} (h : ink x = ink y) (hne : x ≠ y) : far x y := by
  have h₁ : x.1%50=y.1%50 := congrArg (fun e => e.1.val) h
  have h₂ : x.2%50=y.2%50 := congrArg (fun e => e.2.val) h
  unfold far
  by_contra! hx
  apply hne
  exact Prod.ext (by omega) (by omega)

lemma spaced_fraction (I : Finset Cell) :
    ∃ J ⊆ I, (∀ x ∈ J, ∀ y ∈ J, x ≠ y → far x y) ∧ I.card ≤ 2500*J.card := by
  let C := fun z => I.filter (fun x => ink x = z)
  obtain ⟨z,_,hz⟩ := exists_max_image (univ : Finset Ink) (fun c => (C c).card) univ_nonempty
  refine ⟨C z,filter_subset _ _,?_,?_⟩
  · intro x hx y hy hne
    exact ink_far ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hne
  · have hu : I ⊆ univ.biUnion C := by
      intro x hx
      exact mem_biUnion.mpr ⟨ink x,mem_univ _,mem_filter.mpr ⟨hx,rfl⟩⟩
    calc
      _ ≤ _ := card_le_card hu
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _c : Ink, (C z).card := sum_le_sum hz
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ]; simp [Ink]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Ω → Finset Cell} {E : Finset Cell} {p : ℝ}

omit [MeasurableSpace Ω] in
lemma test_eq (hE : ∀ ω, B ω ⊆ E) (P : Finset Cell → Prop) :
    {ω | P (B ω)} =
      ⋃ c ∈ E.powerset, {_ω | P c} ∩
        ⋂ x ∈ E, {ω | x ∈ B ω ↔ x ∈ c} := by
  ext ω
  constructor
  · intro hh
    exact Set.mem_iUnion₂.mpr ⟨B ω,mem_powerset.mpr (hE ω),hh,
      Set.mem_iInter₂.mpr fun _ _ => Iff.rfl⟩
  · intro hh
    obtain ⟨c,hc,hp,hx⟩ := Set.mem_iUnion₂.mp hh
    have he : B ω = c := by
      ext x
      by_cases h : x ∈ E
      · exact Set.mem_iInter₂.mp hx x h
      · exact iff_of_false (fun he => h (hE ω he)) (fun he => h ((mem_powerset.mp hc) he))
    change P (B ω)
    exact he.symm ▸ (show P c from hp)

lemma test_of_sites (hE : ∀ ω, B ω ⊆ E)
    (h : ∀ x ∈ E, MeasurableSet {ω | x ∈ B ω}) :
    ∀ P : Finset Cell → Prop, MeasurableSet {ω | P (B ω)} := by
  intro P
  rw [test_eq hE]
  apply Finset.measurableSet_biUnion
  intro c _
  apply MeasurableSet.inter
  · by_cases hp : P c <;> simp [hp]
  apply Finset.measurableSet_biInter
  intro x hx
  by_cases he : x ∈ c
  · simpa only [he,iff_true] using h x hx
  · simp only [he,iff_false]
    exact (h x hx).compl

theorem sparse_of_colors [IsFiniteMeasure μ] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hE : ∀ ω, B ω ⊆ E) (hm : ∀ x ∈ E, MeasurableSet {ω | x ∈ B ω})
    (hj : ∀ J ⊆ E, (∀ x ∈ J, ∀ y ∈ J, x ≠ y → far x y) →
      μ.real {ω | J ⊆ B ω} ≤ (p^2500)^J.card) :
    Sparse μ B p := by
  refine ⟨hp,test_of_sites hE hm,?_⟩
  intro I
  by_cases hi : I ⊆ E
  · obtain ⟨J,hJ,hf,hc⟩ := spaced_fraction I
    have ht : {ω | I ⊆ B ω} ⊆ {ω | J ⊆ B ω} := fun _ h => hJ.trans h
    exact (measureReal_mono ht (measure_ne_top μ _)).trans
      ((hj J (hJ.trans hi) hf).trans (by rw [← pow_mul]; exact pow_le_pow_of_le_one hp hp' hc))
  · have he : {ω | I ⊆ B ω} = ∅ := Set.eq_empty_of_forall_notMem fun ω h =>
      hi (Finset.Subset.trans h (hE ω))
    rw [he,measureReal_empty]
    exact pow_nonneg hp _

end Debye.Cross
