import DBRatioIsing
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-! The number of legal sign assignments is log-supermodular in the
open bonds. The proof is an explicit injection, not a rank or cluster
count axiom. -/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Spin
variable {ι : Type} [Fintype ι] (S T : Finset (ι × ι))

def Legal (s : Signs ι) : Prop := ∀ e ∈ S, s e.1 = s e.2
abbrev Colors := {s : Signs ι // Legal S s}

def count := (Fintype.card (Colors S) : ℝ)
lemma count_nonneg : 0 ≤ count S := by unfold count; positivity

def delta (u : Colors S × Colors T) : Colors (S ∩ T) := by
  refine ⟨xor u.1 u.2,fun e h => ?_⟩
  rw [xor,u.1.property e (mem_inter.mp h).1,u.2.property e (mem_inter.mp h).2]
  rfl

theorem count_mtp :
    count S * count T ≤ count (S ∩ T) * count (S ∪ T) := by
  have hd (w : Colors (S ∩ T)) : ∃ z : Colors S × Colors T,
      (∃ u, delta S T u = w) → delta S T z = w := by
    by_cases h : ∃ u, delta S T u = w
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨(⟨fun _ => false,fun _ _ => rfl⟩,⟨fun _ => false,fun _ _ => rfl⟩),
        fun H => (h H).elim⟩
  choose g hg using hd
  have he (u : Colors S × Colors T) (i : ι) :
      ((g (delta S T u)).1.val i ^^ (g (delta S T u)).2.val i) = (u.1.val i ^^ u.2.val i) :=
    congrArg (fun w : Colors (S ∩ T) => w.val i) (hg _ ⟨u,rfl⟩)
  have hxor (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) : (a ^^ c) = (b ^^ d) := by
    revert h
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  let inject (u : Colors S × Colors T) : Colors (S ∩ T) × Colors (S ∪ T) :=
    (delta S T u,⟨xor (g (delta S T u)).1 u.1,by
      intro e H
      rcases mem_union.mp H with h|h
      · simp only [xor,(g (delta S T u)).1.property e h,u.1.property e h]
      · simp only [xor,hxor _ _ _ _ (he u e.1),hxor _ _ _ _ (he u e.2),
          (g (delta S T u)).2.property e h,u.2.property e h]⟩)
  have inj : Function.Injective inject := by
    intro u v h
    have h₁ : delta S T u = delta S T v := congrArg Prod.fst h
    have h₂ : xor (g (delta S T u)).1.val u.1.val = xor (g (delta S T v)).1.val v.1.val :=
      congrArg (fun t => t.2.val) h
    rw [h₁] at h₂
    have hx : u.1.val = v.1.val := (toggle (g (delta S T v)).1.val).injective h₂
    have h₃ : xor u.1.val u.2.val = xor v.1.val v.2.val := congrArg Subtype.val h₁
    rw [hx] at h₃
    exact Prod.ext (Subtype.ext hx) (Subtype.ext ((toggle v.1.val).injective h₃))
  have hu := Fintype.card_le_of_injective inject inj
  rw [Fintype.card_prod,Fintype.card_prod] at hu
  unfold count
  exact_mod_cast hu

end Debye.Spin
