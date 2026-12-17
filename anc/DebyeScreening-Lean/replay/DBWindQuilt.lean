import DBWindLimit

/-! Disjoint tiles with smaller observed traces. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Pins
open RealBox
variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] {I J : Finset ι}
  {A B : RealBox ι} {F G : (ι → ℝ) → ℝ}

structure Quilt (ι κ : Type) [DecidableEq ι] where
  D : κ → Finset ι
  T : κ → Finset ι
  p : κ → ι
  core : ∀ i, p i ∈ T i
  inner : ∀ i,T i ⊆ D i
  apart : ∀ i j,i ≠ j → Disjoint (D i) (D j)

namespace Quilt
variable (Q : Quilt ι κ)


def S := univ.biUnion Q.T

def U := univ.biUnion Q.D

omit [Fintype ι] in
lemma mem {i : κ} {x : ι} (hx : x ∈ Q.T i) : x ∈ Q.S :=
  mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

omit [Fintype ι] in
lemma inD {i : κ} {x : ι} (hx : x ∈ Q.D i) : x ∈ Q.U :=
  mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

omit [Fintype ι] [Fintype κ] in
lemma uniq {i j : κ} {x : ι} (hx : x ∈ Q.D i) (hy : x ∈ Q.D j) : i = j :=
  Classical.byContradiction fun h => disjoint_left.mp (Q.apart i j h) hx hy

def move (L : κ → Finset ι) : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun c x := ∑ i,if x∈L i then (2*Real.pi)*c i else 0
  map_add' c d := by
    ext x
    simp only [Pi.add_apply,mul_add,ite_add_zero,← sum_add_distrib]
  map_smul' t c := by
    ext x
    simp only [RingHom.id_apply, Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => by split <;> ring

omit [Fintype ι] in
lemma move_eq (L : κ → Finset ι) (hl : ∀ i,L i ⊆ Q.D i)
    {i : κ} {x : ι} (hx : x ∈ L i) (c : κ → ℝ) : move L c x = 2*Real.pi*c i := by
  change (∑ j,if x ∈ L j then 2*Real.pi*c j else 0) = _
  rw [Fintype.sum_eq_single i,ite_eq_left hx]
  intro j hj
  exact ite_eq_right (fun hv => hj (Q.uniq (hl j hv) (hl i hx)))

omit [Fintype ι] in
lemma move_zero (L : κ → Finset ι) {x : ι} (hx : ∀ i, x ∉ L i)
    (c : κ → ℝ) : move L c x = 0 :=
  sum_eq_zero fun i _ => ite_eq_right (hx i)

def wind : Winding ι κ Q.S where
  point := Q.p
  point_in i := Q.mem (Q.core i)
  step := move Q.T
  supp c _ hx := move_zero _ (fun _ h => hx (Q.mem h)) c
  eval c i := Q.move_eq _ Q.inner (Q.core i) c

omit [Fintype ι] in
lemma offset (k : κ → ℤ) {i : κ} {x : ι} (hx : x ∈ Q.T i) :
    Q.wind.offset k x = 2*Real.pi*(k i:ℝ) :=
  Q.move_eq _ Q.inner hx (fun j => (k j:ℝ))

def lift (k : κ → ℤ) := move Q.D (fun j => (k j:ℝ))

omit [Fintype ι] in
lemma lift_in (k : κ → ℤ) {i : κ} {x : ι} (hx : x ∈ Q.D i) :
    Q.lift k x = 2*Real.pi*(k i:ℝ) :=
  Q.move_eq _ (fun _ => Subset.refl _) hx _

omit [Fintype ι] in
lemma lift_out (k : κ → ℤ) {x : ι} (hx : x ∉ Q.U) : Q.lift k x = 0 :=
  move_zero _ (fun _ h => hx (Q.inD h)) _

omit [Fintype ι] in
lemma lift_eq (k : κ → ℤ) {x : ι} (hx : x ∈ Q.S) : Q.lift k x = Q.wind.offset k x := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  rw [Q.lift_in k (Q.inner i hi),Q.offset k hi]

end Quilt
end Debye.Pins
