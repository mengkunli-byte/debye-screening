import DBPinScreen

/-!
# Many separated patches with arbitrary sizes
The index set is not required to be finite; only the selected family U is.
-/
open Finset MeasureTheory
noncomputable section
namespace Debye.Pins

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] {B : RealBox ι}
    {T D : κ → Finset ι} {U : Finset κ} {S : Finset ι}

structure Islands (B : RealBox ι) (S : Finset ι) (U : Finset κ) (D : κ → Finset ι) : Prop where
  iso : ∀ i ∈ U,Isolates B S (D i)
  pair : ∀ i ∈ U,∀ j ∈ U,i ≠ j → Disjoint (D i) (D j)

lemma Admits.rat_empty (h : Admits B S) (ha : ∀ i,0 ≤ B.activity i) :
    rat B S ∅ = 1 := by rw [rat,sdiff_empty,div_self (h.pos ha _).ne']

lemma Islands.rat_prod (h : Islands B S U D)
    (ht : ∀ i ∈ U,T i ⊆ D i) (hs : Admits B S) (ha : ∀ i,0 ≤ B.activity i) :
    rat B S (U.biUnion T) = ∏ i ∈ U,rat B (D i) (T i) := by
  classical
  induction U using Finset.induction_on generalizing S with
  | empty => simp [hs.rat_empty ha]
  | @insert i U hi ih =>
    have he := h.iso i (mem_insert_self _ _)
    have hf := ht i (mem_insert_self _ _)
    rw [biUnion_insert,hs.rat_chain ha,he.rat_eq hs ha hf,prod_insert hi]
    congr 1
    have hd : Islands B (S \ T i) U D := by
      refine ⟨fun j hj => ?_,fun j hj k hk =>
        h.pair j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)⟩
      have hh := h.iso j (mem_insert_of_mem hj)
      refine hh.trim (fun x hx => mem_sdiff.mpr ⟨hh.sub hx,?_⟩) sdiff_subset
      exact fun h' => disjoint_left.mp
        (h.pair j (mem_insert_of_mem hj) i (mem_insert_self _ _) (ne_of_mem_of_not_mem hj hi))
          hx (hf h')
    exact ih hd (fun j hj => ht j (mem_insert_of_mem hj)) (hs.mono sdiff_subset)

omit [Fintype ι] in
lemma test_prod {F : κ → (ι → ℝ) → ℝ} (h : ∀ i ∈ U,TestOn (F i) (T i)) :
    TestOn (fun x => ∏ i ∈ U,F i x) (U.biUnion T) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [prod_empty];exact test_one _
  | @insert i U hi ih =>
    simp only [prod_insert hi,biUnion_insert]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma Islands.probe_prod (h : Islands B S U D)
    {F : κ → (ι → ℝ) → ℝ} (hf : ∀ i ∈ U,TestOn (F i) (D i))
    (hs : Admits B S) (ha : ∀ i,0 ≤ B.activity i) :
    probe B S (fun x => ∏ i ∈ U,F i x) = ∏ i ∈ U,probe B (D i) (F i) := by
  classical
  induction U using Finset.induction_on generalizing S with
  | empty => simp only [prod_empty]; exact hs.one_probe ha
  | @insert i U hi ih =>
    have he := h.iso i (mem_insert_self _ _)
    have hf' := hf i (mem_insert_self _ _)
    have h₀ (j) (hj : j ∈ U) : D j ⊆ S \ D i := by
      intro x hx
      exact mem_sdiff.mpr ⟨(h.iso j (mem_insert_of_mem hj)).sub hx,
        disjoint_left.mp (h.pair j (mem_insert_of_mem hj) i (mem_insert_self _ _)
          (ne_of_mem_of_not_mem hj hi)) hx⟩
    have ht := (test_prod (U:=U) (T:=D) (F:=F)
      (fun j hj => hf j (mem_insert_of_mem hj))).mono (biUnion_subset.mpr h₀)
    have hd : Islands B (S \ D i) U D :=
      ⟨fun j hj => (h.iso j (mem_insert_of_mem hj)).trim (h₀ j hj) sdiff_subset,
        fun j hj k hk => h.pair j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)⟩
    have e : D i ∪ (S \ D i) = S := by rw [union_comm];exact sdiff_union_of_subset he.sub
    have hw := he.split.probe (by rw [e];exact hs) ha hf' ht
    rw [e,ih hd (fun j hj => hf j (mem_insert_of_mem hj)) (hs.mono sdiff_subset)] at hw
    simp only [prod_insert hi]
    exact hw

end Debye.Pins
