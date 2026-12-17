import DBAnchors
import DBRatioNewman

/-!
# Paying for an insertion, before any anchor locations are averaged

A determinant may depend on the patch, the earlier pins and the radius.
It cancels separately for each choice of the two radii. Lipschitz
envelopes can therefore be averaged over the radii only afterwards.
-/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [Fintype ι]
    {a b : ι → ℝ} {C : ι → ι → ℝ} {σ : ℝ}

def tally (a b : ι → ℝ) (C : ι → ι → ℝ) :=
  ∑ x, ∑ y, a x * (b y * C x y)

lemma tally_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ∀ x y, 0 ≤ C x y) :
    0 ≤ tally a b C :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (ha x) (mul_nonneg (hb y) (hc x y))

lemma tally_mono {u v : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : a ≤ u) (hv : b ≤ v) (hc : ∀ x y, 0 ≤ C x y) :
    tally a b C ≤ tally u v C := by
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  exact fun y _ => mul_le_mul (hu x) (mul_le_mul_of_nonneg_right (hv y) (hc x y))
    (mul_nonneg (hb y) (hc x y)) ((ha x).trans (hu x))

structure Insertion (Z : ℕ → ℕ → ℝ) (i j : ℕ)
    (a b : ι → ℝ) (C : ι → ι → ℝ) : Prop where
  /-- The original functions are normalized by a fixed positive lower
  bound on their expectations. The two determinants absorb this factor.
  The field on the still free sites is represented by a real box; one
  may adjoin independent unused coordinates at zero pins. -/
  data : ∃ (B : RealBox ι) (f g : (ι → ℝ) → ℝ) (D E σ : ℝ),
    B.Grounded ∧ 0 < Z i j ∧ 0 < D ∧ 0 < E ∧
    1 ≤ (∫ x,f x ∂B.law) ∧ 1 ≤ (∫ x,g x ∂B.law) ∧ 0 < (∫ x,f x*g x ∂B.law) ∧
    CoordLip (fun x => σ * a x) f ∧ CoordLip (fun y => σ * b y) g ∧
    (∀ x y, σ^2 * fieldCov B.law x y ≤ C x y) ∧
    Z (i+1) j = Z i j * onePin B.law D f ∧
    Z i (j+1) = Z i j * onePin B.law E g ∧
    Z (i+1) (j+1) = Z i j * mixedPin B.law D E f g

variable {Z : ℕ → ℕ → ℝ} {i j : ℕ}

theorem Insertion.pay (h : Insertion Z i j a b C) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    inc Z i j ≤ tally a b C := by
  obtain ⟨B,f,g,D,E,r,hw,hz,hD,hE,hf,hg,hfg,h₁,h₂,hc,hu,hv,ht⟩ := h.data
  have := B.prob hw
  have hl := B.coord_L2 hw
  rw [inc,hu,hv,ht]
  apply le_trans ((B.assoc hw).log_cost (fieldSum_mem _ hl) (fieldSum_mem _ hl)
    (h₁.mem hl) (h₂.mem hl) h₁.envelopes.1 h₁.envelopes.2
    h₂.envelopes.1 h₂.envelopes.2 hz hD hE zero_lt_one hf hg hfg)
  rw [one_pow,div_one,fieldCov_sum hl]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  linarith only [mul_le_mul_of_nonneg_left (hc x y) (mul_nonneg (ha x) (hb y))]

variable {U V : Type} [Fintype U] [Fintype V]

lemma tally_avg (u : U → ι → ℝ) (v : V → ι → ℝ) :
    (∑ w : U × V,tally (u w.1) (v w.2) C) =
      tally (fun x => ∑ r,u r x) (fun y => ∑ s,v s y) C := by
  unfold tally
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [Fintype.sum_prod_type]
  simp only [←mul_sum,←sum_mul]

lemma average [Nonempty U] [Nonempty V]
    (u : U → ι → ℝ) (v : V → ι → ℝ) (hu : ∀ r, 0 ≤ u r) (hv : ∀ s, 0 ≤ v s)
    (hc : ∀ x y, 0 ≤ C x y)
    (ha : ∀ x, (∑ r,u r x) ≤ Fintype.card U * a x)
    (hb : ∀ y, (∑ s,v s y) ≤ Fintype.card V * b y)
    (h : ∀ r s, Insertion Z i j (u r) (v s) C) :
    inc Z i j ≤ tally a b C := by
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (U × V) : ℝ) by positivity)
  rw [← card_univ,←nsmul_eq_mul,←sum_const]
  apply le_trans (sum_le_sum fun w _ => (h w.1 w.2).pay (hu _) (hv _))
  rw [tally_avg]
  apply le_trans (tally_mono (fun x => sum_nonneg fun r _ => hu r x)
    (fun y => sum_nonneg fun s _ => hv s y) ha hb hc)
  rw [card_univ,Fintype.card_prod,Nat.cast_mul]
  simp only [tally,mul_sum]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  exact le_of_eq (by ring)

end Debye.Pins
