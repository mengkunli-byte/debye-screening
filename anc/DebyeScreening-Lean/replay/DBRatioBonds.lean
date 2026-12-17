import DBRatioDensity
open MeasureTheory Finset

noncomputable section
namespace Debye.Aligned

variable {α : Type} [Fintype α] {A B C : Aligned α}

/-- Finite sums of nonnegative rank-one changes, including simultaneous
restoration of missing bonds and grounding at the ambient boundary. -/
inductive Raises (A : Aligned α) : Aligned α → Prop
  | refl : Raises A A
  | step {B : Aligned α} (H : Raises A B) {s : ℝ} (hs : 0 ≤ s)
      (L : (α → ℝ) →ₗ[ℝ] ℝ) : Raises A (B.increase s hs L)

theorem Raises.trans (h : A.Raises B) (g : B.Raises C) : A.Raises C := by
  induction g with
  | refl => exact h
  | step _ hs L ih => exact ih.step hs L

theorem Raises.of_sum {I : Type*} (s : Finset I) (b : I → ℝ)
    (L : I → (α → ℝ) →ₗ[ℝ] ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (ha : B.activity = A.activity)
    (hq : ∀ x, B.q x = A.q x + ∑ i ∈ s, b i * (L i x)^2) :
    A.Raises B := by
  classical
  suffices ∃ C : Aligned α, A.Raises C ∧ C.activity = A.activity ∧
      ∀ x, C.q x = A.q x + ∑ i ∈ s, b i * (L i x)^2 by
    obtain ⟨C,hc,e,f⟩ := this
    have eq : C.q = B.q := funext fun x => (f x).trans (hq x).symm
    have ea := e.trans ha.symm
    have ec : C = B := by cases C; cases B; congr
    rwa [← ec]
  clear hq
  induction s using Finset.induction_on with
  | empty => exact ⟨A, .refl, rfl, by simp⟩
  | @insert i s hi ih =>
    have hi0 := hb i (mem_insert_self _ _)
    have hs : 0 ≤ b i / 2 := by positivity
    obtain ⟨C,hc,e,f⟩ := ih (fun j hj => hb _ (mem_insert_of_mem hj))
    refine ⟨C.increase _ hs (L i), hc.step hs _, e, fun x => ?_⟩
    simp only [increase, f, sum_insert hi]
    ring

variable {κ ι : Type} [Fintype κ] [Fintype ι]
variable {T : LatentSpan κ ι →ₗ[ℝ] (α → ℝ)}

omit [Fintype κ] [Fintype ι] in
theorem Raises.proper (h : A.Raises B) (p : A.Proper T) : B.Proper T := by
  induction h with
  | refl => exact p
  | step _ hs L ih => exact ih.raise hs L

theorem Raises.compare (h : A.Raises B) (p : A.Proper T) (y θ : α → ℝ) :
    B.mass (along T) y θ (mix κ ι) / B.mass (along T) 0 0 (mix κ ι) ≤
    A.mass (along T) y θ (mix κ ι) / A.mass (along T) 0 0 (mix κ ι) := by
  induction h with
  | refl => exact le_rfl
  | step h hs L ih => exact ((h.proper p).precision y θ hs L).trans ih

theorem Raises.dom (h : A.Raises B) (p : A.Proper T) (y θ : α → ℝ) :
    B.mass (along T) y θ (mix κ ι) * A.mass (along T) 0 0 (mix κ ι) ≤
    A.mass (along T) y θ (mix κ ι) * B.mass (along T) 0 0 (mix κ ι) :=
  (div_le_div_iff₀ (B.mass_pos _ _ _ ((h.proper p).fiber_int 0 0))
    (A.mass_pos _ _ _ (p.fiber_int 0 0))).mp (h.compare p y θ)

end Debye.Aligned

namespace Debye.RealBox
variable {α : Type} [Fintype α]
theorem restore {A B : RealBox α} (hK : 0 ≤ A.K)
    (ha : ∀ i, 0 ≤ A.activity i) (hb : ∀ i, 0 ≤ B.activity i)
    (hk : B.K = A.K) (hact : B.activity = A.activity)
    (hedges : A.bonds ⊆ B.bonds) (hm : ∀ i, A.mass i ≤ B.mass i) :
    (A.aligned ha).Raises (B.aligned hb) := by
  classical
  let pr (i : α) : (α → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let C : RealBox α := {A with mass := B.mass}
  apply Aligned.Raises.trans (B := C.aligned ha)
  · apply Aligned.Raises.of_sum (A := A.aligned ha) (B := C.aligned ha) univ (fun i => B.mass i - A.mass i)
      (fun i => LinearMap.proj i) (fun i _ => sub_nonneg.mpr (hm i)) rfl
    intro x
    change C.q x = A.q x + ∑ i, (B.mass i - A.mass i) * (x i)^2
    simp only [q, C, sub_mul, sum_sub_distrib]
    ring
  · apply Aligned.Raises.of_sum (B.bonds \ A.bonds) (fun _ => A.K)
      (fun i => pr i.1 - pr i.2) (fun _ _ => hK) hact
    intro x
    change B.q x = C.q x + ∑ i ∈ B.bonds \ A.bonds, A.K * (x i.1 - x i.2)^2
    simp only [q, C, hk, add_assoc]
    rw [add_comm (∑ i ∈ A.bonds, A.K * (x i.1 - x i.2)^2), sum_sdiff hedges]

end Debye.RealBox
