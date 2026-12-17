import DBRatioSite

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Slits
open Grid Pins

variable {n N ℓ : ℕ} {d A t bK M Z V : ℝ} {b : Wall} {H X J U : Finset (Site n)}
   {c i j : Site n} {Q : Vessel (Site n)} {B D : RealBox (Site n)}


variable {ξ : Type} [Fintype ξ]

def part (X : ξ → Finset (Site n)) (r : ℕ) :=
  (univ.filter (fun i => ((Fintype.equivFin ξ) i).val < r)).biUnion X

def rateAt (f : ξ → Site n) (N : ℕ) (C : ℝ) (r : ℕ) : Site n → ℝ :=
  if h : r < Fintype.card ξ then allow (f ((Fintype.equivFin ξ).symm ⟨r,h⟩)) N C else 0

lemma part_sub (X : ξ → Finset (Site n)) (r : ℕ) :
    part X r ⊆ bank X := by
  intro j hj
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨i,mem_univ i,hi⟩

lemma part_start (X : ξ → Finset (Site n)) : part X 0=∅ := by simp [part]

lemma part_end (X : ξ → Finset (Site n)) :
    part X (Fintype.card ξ)=bank X := by
  have hh (i : ξ) : ((Fintype.equivFin ξ) i).val < Fintype.card ξ :=
    ((Fintype.equivFin ξ) i).isLt
  simp [part,bank,hh]

lemma part_add (X : ξ → Finset (Site n)) {r : ℕ} (hr : r<Fintype.card ξ) :
    part X (r+1) = part X r ∪ X ((Fintype.equivFin ξ).symm ⟨r,hr⟩) := by
  let e := Fintype.equivFin ξ
  ext i
  simp only [part,mem_union,mem_biUnion,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,hi⟩
    by_cases he : (e j).val=r
    · right
      have hh : j=e.symm ⟨r,hr⟩ := (Equiv.eq_symm_apply e).mpr (Fin.ext he)
      exact hh ▸ hi
    left
    exact ⟨j,lt_of_le_of_ne (Nat.le_of_lt_succ hj) he,hi⟩
  rintro (⟨j,hj,hi⟩|hi)
  · exact ⟨j,by omega,hi⟩
  exact ⟨e.symm ⟨r,hr⟩,by simp [e],hi⟩

lemma rateAt_nn (f : ξ → Site n) (N : ℕ) {C : ℝ} (hC : 0≤C) (r : ℕ) :
    0 ≤ rateAt f N C r := by
  unfold rateAt
  split
  · exact allow_nn _ _ hC
  exact le_rfl

lemma rateAt_sum (f : ξ → Site n) (N : ℕ) (C : ℝ) (i : Site n) :
    (∑ r∈range (Fintype.card ξ), rateAt f N C r i) = invoice f N C i := by
  rw [←Fin.sum_univ_eq_sum_range]
  simp only [rateAt,Fin.isLt,↓reduceDIte,Fin.eta]
  exact Equiv.sum_comp (Fintype.equivFin ξ).symm (fun j => allow (f j) N C i)

end Debye.Slits
