import DBPinTrim

/-!
# The whole observed patch can replace its enclosing inner trace

This works for both a period quotient and a massive local box.  There
is no use here of a two-copy rule for a sum of mixed lattice pins.
-/
open Finset MeasureTheory
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {H O T U : Finset ι} {B : RealBox ι}

structure Screen (B : RealBox ι) (T H O U : Finset ι) : Prop where
  in_core : T ⊆ U
  in_outer : U ⊆ Oᶜ
  separate : Disjoint H O
  isolate : Isolates B Hᶜ U

namespace Vessel

variable (P : Vessel ι)

lemma exponent (H O : Finset ι) :
    Real.exp (P.logPair H O) =
      (P.amount (H ∪ O) / P.amount O) / (P.amount H / P.free) := by
  rw [logPair,Real.exp_sub,Real.exp_sub,Real.exp_sub,
    Real.exp_log (P.amount_pos _),Real.exp_log (P.amount_pos _),
    Real.exp_log (P.amount_pos _),Real.exp_log P.good]

lemma pinned (h : H.Nonempty) (T : Finset ι) :
    P.amount (H ∪ T) / P.amount H = rat P.B Hᶜ T := by
  rw [P.amount_of (h.mono subset_union_left),P.amount_of h,rat,
    show (H ∪ T)ᶜ = Hᶜ \ T from by ext; simp]

theorem guard (h : Screen P.B T H O U) (ht : T.Nonempty) (hh : H.Nonempty) :
    P.logPair T O ≤ P.logPair H O := by
  have hd : Disjoint (H ∪ T) O := by
    refine disjoint_union_left.mpr ⟨h.separate,disjoint_left.mpr ?_⟩
    exact fun _ hi => mem_compl.mp (h.in_outer (h.in_core hi))
  have hu : U ⊆ (H ∪ O)ᶜ := by
    intro i hi
    simp [mem_compl.mp (h.isolate.sub hi),mem_compl.mp (h.in_outer hi)]
  have he := (h.isolate.trim hu (compl_subset_compl.mpr subset_union_left)).rat_eq
    (P.interior _ (hh.mono subset_union_left)) P.pos h.in_core
  rw [←h.isolate.rat_eq (P.interior _ hh) P.pos h.in_core,
    ← P.pinned (hh.mono subset_union_left),← P.pinned hh] at he
  have hz := congrArg Real.log he
  rw [Real.log_div (P.amount_pos _).ne' (P.amount_pos _).ne',
      Real.log_div (P.amount_pos _).ne' (P.amount_pos _).ne',
      union_right_comm H O T] at hz
  apply (P.log_le ht subset_union_right hd).trans
  unfold logPair
  linarith

lemma massive_amount (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i) (T : Finset ι) :
    (massive B h ha).amount T = fibre B Tᶜ 0 := by
  by_cases ht : T.Nonempty
  · exact (massive B h ha).amount_of ht
  rw [not_nonempty_iff_eq_empty.mp ht,amount_zero,compl_empty,fibre_all]
  rfl

theorem massive_guard (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (hc : Screen B T H O U) (ht : T.Nonempty) (hh : H.Nonempty) {C : ℝ}
    (hC : (massive B h ha).logPair H O ≤ C) :
    rat B Oᶜ T ≤ Real.exp C * rat B univ T := by
  have hz := Real.exp_le_exp.mpr (((massive B h ha).guard hc ht hh).trans hC)
  rw [exponent,massive_amount,massive_amount,massive_amount] at hz
  have hpos := (admits_all h univ).rat_pos ha T
  rw [rat_all] at hpos
  rw [rat_all,rat,show Oᶜ \ T = (T ∪ O)ᶜ from by ext; simp [and_comm]]
  exact (div_le_iff₀ hpos).mp hz

end Vessel
end Debye.Pins
