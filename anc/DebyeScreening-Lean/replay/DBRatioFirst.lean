import DBRatioLedger

/-! The two-patch ratio needs only a one-sided input: move the
first patch up to the boundary of the second by pin monotonicity.
This applies equally to massive and angularly normalized vessels. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I X Y : Finset ι} {B : RealBox ι}
  {a : ι → ℝ} {C L E : ℝ}

lemma rat_ceiling (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i) (hx : X ⊆ I)
    (hC : 0 < C)
    (ho : PhaseWindow a C L (oldZ B I)) (hn : PhaseWindow a C L (newZ B I X)) :
    rat B I X ≤ toll B I X * C^2 := by
  have hu : rat B I X = offer B I X 0 := by
    have hw : wipe I 0 = 0 := by ext i;simp [wipe]
    rw [offer,hw]
    rfl
  have hv : 0 < oldZ B I 0 := wave_ext_pos h ha _
  have hs : newZ B I X 0 / oldZ B I 0 ≤ C^2 :=
    (div_le_iff₀ hv).mpr (((le_abs_self _).trans (hn.upper _)).trans
      (by rw [sq,mul_assoc];exact le_mul_of_one_le_right hC.le (ho.lower _)))
  rw [hu,offer_exact h ha hx]
  apply (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (toll_pos h X).le (Real.exp_pos _).le)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (toll_pos h X).le
    (Real.exp_le_one_iff.mpr (by linarith only [h.q_nn (jump B I X 0)]))) (sq_nonneg _)

def firstPrice (C E : ℝ) := 4*Real.log C + E/2

lemma firstPrice_exp (hC : 0 < C) (E : ℝ) :
    Real.exp (firstPrice C E) = C^4 / Real.exp (-E/2) := by
  rw [firstPrice,Real.exp_add,show 4*Real.log C = Real.log (C^4) by
    rw [Real.log_pow];norm_num,Real.exp_log (by positivity),neg_div,Real.exp_neg,div_inv_eq_mul]

theorem Vessel.first_bound (Q : Vessel ι)
    (hx : X ⊆ I) (hy : Y.Nonempty) (hd : Disjoint I Y)
    (hC : 0 < C)
    (ho : PhaseWindow a C L (oldZ Q.B I)) (hn : PhaseWindow a C L (newZ Q.B I X))
    (hf : floorCost Q.B I X C E ≤ Q.amount X / Q.free) :
    Q.logPair X Y ≤ firstPrice C E := by
  have hi : I ⊆ Yᶜ := fun _ ht => mem_compl.mpr (disjoint_left.mp hd ht)
  have hh := Q.interior Y hy
  have hu : Q.amount (X ∪ Y) / Q.amount Y ≤ toll Q.B I X * C^2 := by
    rw [Q.amount_of (hy.mono subset_union_right),Q.amount_of hy,
      show (X ∪ Y)ᶜ = Yᶜ \ X by ext i; simp;tauto]
    exact (hh.rat_mono Q.pos hx hi).trans (rat_ceiling (hh.mono hi) Q.pos hx hC ho hn)
  have hv : 0 < Q.amount X / Q.free := div_pos (Q.amount_pos _) Q.good
  have hp : 0 < Q.amount (X ∪ Y) / Q.amount Y := div_pos (Q.amount_pos _) (Q.amount_pos _)
  rw [Vessel.logPair,←Real.log_div (Q.amount_pos _).ne' (Q.amount_pos _).ne',
    ←Real.log_div (Q.amount_pos _).ne' Q.good.ne',←Real.log_div hp.ne' hv.ne',
    Real.log_le_iff_le_exp (div_pos hp hv),div_le_iff₀ hv]
  apply hu.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le)
  rw [firstPrice_exp hC,floorCost]
  field_simp
  exact le_rfl

end Debye.Pins
