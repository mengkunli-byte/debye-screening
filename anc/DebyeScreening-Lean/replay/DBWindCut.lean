import DBWindQuilt

/-! Grounding every disconnected island by precisely one true spring. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Pins
open RealBox
variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] {I J : Finset ι}
  {A B : RealBox ι} {F G : (ι → ℝ) → ℝ}

namespace Quilt
variable (Q : Quilt ι κ)


open Winding

def stake := Q.Uᶜ ∪ univ.image Q.p

def cut (B : RealBox ι) (r : ℝ) : RealBox ι :=
  tiles {B with mass := fun x => if x ∈ Q.stake then r else 0} univ Q.D

/-- A graph connected to its centre in every individual island. -/
def ties (B : RealBox ι) : Prop :=
  ∀ i (E : Set ι), (∃ x ∈ Q.D i,x ∈ E) →
    (∀ e ∈ B.bonds, e.1 ∈ Q.D i → e.2 ∈ Q.D i → (e.1 ∈ E ↔ e.2 ∈ E)) → Q.p i ∈ E

omit [Fintype ι] [Fintype κ] in
lemma p_in (i : κ) : Q.p i ∈ Q.D i := Q.inner i (Q.core i)

omit [Fintype ι] [Fintype κ] in
lemma p_inj : Function.Injective Q.p :=
  fun i j he => Q.uniq (Q.p_in i) (by rw [he]; exact Q.p_in j)

lemma stake_center (i : κ) : Q.p i ∈ Q.stake := mem_union_right _ (mem_image_of_mem _ (mem_univ _))

variable {r : ℝ}

lemma stake_inside {i : κ} {x : ι} (hx : x ∈ Q.D i) (hh : x ∈ Q.stake) : x = Q.p i := by
  rcases mem_union.mp hh with h|h
  · exact False.elim (mem_compl.mp h (Q.inD hx))
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact congrArg Q.p (Q.uniq (Q.p_in j) hx)

lemma cut_ground (hk : 0 < B.K) (ht : Q.ties B) (hr : 0 < r) : (Q.cut B r).Grounded := by
  refine ⟨hk,fun i => ?_,?_⟩
  · simp only [cut,tiles]
    split <;> positivity
  rintro E ⟨x,hx⟩ he
  by_cases hu : x ∈ Q.U
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
    have h₁ := ht i E ⟨x,hi,hx⟩ (fun e h a b =>
      he e (mem_filter.mpr ⟨h,i,mem_univ _,a,b⟩))
    exact ⟨_,h₁,by simpa [cut,tiles,Q.stake_center i] using hr⟩
  have hv : x ∈ Q.stake := mem_union_left _ (mem_compl.mpr hu)
  exact ⟨x,hx,by simpa [cut,tiles,hv] using hr⟩

lemma restore (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (ht : Q.ties B) (hr : 0 < r) : Restore (Q.cut B r) (surcharge B Q.stake r) := by
  have hl x : B.mass x ≤ (surcharge B Q.stake r).mass x :=
    le_add_of_nonneg_right (by split <;> positivity)
  have hb : (surcharge B Q.stake r).Grounded := by
    refine ⟨h.1,fun i => (h.2.1 i).trans (hl i),?_⟩
    intro E he hc
    obtain ⟨x,hx,hp⟩ := h.2.2 E he hc
    exact ⟨x,hx,hp.trans_le (hl x)⟩
  exact restore_of (Q.cut_ground h.1 ht hr) hb ha rfl rfl (filter_subset _ _)
    (fun i => le_add_of_nonneg_left (h.2.1 i))

lemma islands (B : RealBox ι) (r : ℝ) : Islands (Q.cut B r) univ univ Q.D :=
  islands_tiles _ (fun i _ j _ => Q.apart i j)

lemma spring_energy (B : RealBox ι) (r : ℝ) (x : ι → ℝ) (k : κ → ℤ) :
    (Q.cut B r).q (x + Q.lift k) - (Q.cut B r).q x =
      r*(Q.wind.amplitude (x+Q.lift k) - Q.wind.amplitude x) := by
  have h₁ : (∑ e ∈ (Q.cut B r).bonds, B.K*((x+Q.lift k) e.1-(x+Q.lift k) e.2)^2) =
      ∑ e ∈ (Q.cut B r).bonds, B.K*(x e.1 - x e.2)^2 := by
    apply sum_congr rfl
    intro e he
    obtain ⟨i,_,hi,hj⟩ := (mem_filter.mp he).2
    simp [Q.lift_in k hi,Q.lift_in k hj]
  unfold q
  rw [show (Q.cut B r).K = B.K from rfl,h₁,add_sub_add_right_eq_sub,←sum_sub_distrib]
  let g := fun y => (Q.cut B r).mass y * ((x+Q.lift k) y)^2 - (Q.cut B r).mass y * (x y)^2
  change (∑ i,g i) = _
  have h₂ : (∑ i,g i) = ∑ i,g (Q.p i) := by
    rw [← sum_image (f:=g) Q.p_inj.injOn]
    symm
    apply sum_subset (subset_univ _)
    intro y _ hy
    by_cases hu : y ∈ Q.U
    · have hx : y ∉ Q.stake := fun hh =>
        (mem_union.mp hh).elim (fun h => mem_compl.mp h hu) hy
      simp [g,cut,tiles,hx]
    simp [g,Q.lift_out k hu]
  rw [h₂,amplitude,amplitude,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [g,cut,tiles,Q.stake_center,↓reduceIte,wind,mul_sub]

end Quilt
end Debye.Pins
