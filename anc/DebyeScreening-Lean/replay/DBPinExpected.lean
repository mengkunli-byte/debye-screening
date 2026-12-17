import DBPinVessel

/-! Susceptibility is charged in expectation over histories, never
conditional on the future anchor. All older pointwise versions remain
available. The plan and cost model are exactly those of DBAnchors. -/
noncomputable section
open MeasureTheory Finset
namespace Debye.Pins
section
variable {b n m : ℕ} {A R C : ℝ}
    {β γ X Y : Type*} [Fintype β] [Fintype γ]
    (U : Plan n β X b A R) (V : Plan m γ Y b A R)

variable [Fintype X] [Fintype Y]

theorem weighted_chargeE (hA : 0 ≤ A) (hR : 0 < R)
    {i j : ℕ} (hi : i ≤ b) (hj : j ≤ b)
    (F : Couple n m β γ → X → Y → ℝ) (hf : ∀ ω x y, 0 ≤ F ω x y)
    (hp : ∀ x y ω ξ, Seen (i:=i) (j:=j) (fun w => F w x y) ω ξ)
    (ht : (∑ ω, ∑ x, ∑ y, F ω x y) ≤ (Fintype.card (Couple n m β γ):ℝ) * total C R i j) :
    Av (fun ω => paired U V i j (F ω) ω)
      (fun _ => price A R b i * price A R b j * total C R i j) := by
  refine Av.trans
    (Av.sum univ fun x _ => Av.sum univ fun y _ =>
       two_charge U V hA hR.le hi hj x y (fun ω => F ω x y)
          (fun _ => hf _ x y) (hp x y)) ?_
  unfold Av
  simp_rw [← mul_sum]
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left ht
    (mul_nonneg (price_nonneg hA hR.le b i) (price_nonneg hA hR.le b j))

theorem anchorsE [Nonempty β] [Nonempty γ] (hA : 0 ≤ A) (hR : 0 < R)
    (hC : 0 ≤ C) (hb : (b:ℝ) ≤ R) (hb' : R ≤ ((b:ℝ)+1)^2)
    (Z : Couple n m β γ → ℕ → ℕ → ℝ)
    (F : ℕ → ℕ → Couple n m β γ → X → Y → ℝ)
    (hf : ∀ i ≤ b, ∀ j ≤ b, ∀ ω x y, 0 ≤ F i j ω x y)
    (hp : ∀ i ≤ b, ∀ j ≤ b, ∀ x y ω ξ,
      Seen (i:=i) (j:=j) (fun w => F i j w x y) ω ξ)
    (ht : ∀ i ≤ b, ∀ j ≤ b, (∑ ω, ∑ x, ∑ y, F i j ω x y) ≤ (Fintype.card (Couple n m β γ):ℝ) * total C R i j)
    (hz : ∀ ω i, i ≤ b → ∀ j ≤ b,
      inc (Z ω) i j ≤ first C i j + paired U V i j (F i j ω) ω) :
    ∃ ω, logCost (Z ω) b ≤ C+20*C*A^2 := by
  apply Av.exists (f:=fun ω => logCost (Z ω) b) (g:=fun _ => C+20*C*A^2)
  let G (i j : ℕ) (ω : Couple n m β γ) := first C i j + paired U V i j (F i j ω) ω
  have h0 (i) (hi : i ∈ range (b+1)) (j) (hj : j ∈ range (b+1)) :
      Av (G i j) (fun _ => bill A R C b i j) := by
    have hu : i ≤ b := Nat.le_of_lt_succ (mem_range.mp hi)
    have hv : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
    exact Av.shift _ (weighted_chargeE U V hA hR hu hv (F i j)
      (hf _ hu _ hv) (hp _ hu _ hv) (ht _ hu _ hv))
  apply Av.trans _ ((Av.sum (range (b+1)) fun i hi => Av.sum (range (b+1)) (h0 i hi)).trans
    (Av.point fun _ => bill_sum hR hC hb hb'))
  apply Av.point
  intro ω
  exact pin_bound (Z ω) (fun i j => G i j ω) (b+1) (b+1)
    (fun i hi j hj => hz ω i (Nat.le_of_lt_succ hi) j (Nat.le_of_lt_succ hj))

end

variable {ι : Type} [Fintype ι]
variable {β γ : Type} [Fintype β] [Fintype γ] {b n m : ℕ} {A R C : ℝ}

structure BookE (U : Plan n β ι b A R) (V : Plan m γ ι b A R) (C : ℝ)
    (Z : Couple n m β γ → ℕ → ℕ → ℝ) where
  past : ℕ → ℕ → Couple n m β γ → History ι
  visible : ∀ i ≤ b, ∀ j ≤ b, ∀ ω ξ : Couple n m β γ,
    Past i ω.1 ξ.1 → Past j ω.2 ξ.2 → past i j ω = past i j ξ
  susceptibility : ∀ i ≤ b, ∀ j ≤ b,
    (∑ ω, (past i j ω).meanSquare) ≤ (Fintype.card (Couple n m β γ):ℝ) * total C R i j
  firstPair : ∀ ω, inc (Z ω) 0 0 ≤ C
  insert : ∀ i ≤ b, ∀ j ≤ b, 0 < i+j → ∀ ω,
    inc (Z ω) i j ≤ tally (U.patch i ω.1) (V.patch j ω.2) (past i j ω).kernel

variable {U : Plan n β ι b A R} {V : Plan m γ ι b A R}
    {Z : Couple n m β γ → ℕ → ℕ → ℝ}

theorem BookE.bound [Nonempty β] [Nonempty γ] (D : BookE U V C Z)
    (hA : 0 ≤ A) (hR : 0 < R) (hC : 0 ≤ C)
    (hb : (b:ℝ) ≤ R) (hb' : R ≤ ((b:ℝ)+1)^2) :
    ∃ ω, logCost (Z ω) b ≤ C+20*C*A^2 := by
  apply anchorsE U V hA hR hC hb hb' Z (fun i j ω => (D.past i j ω).kernel)
  · exact fun _ _ _ _ _ => History.pos _
  · intro i hi j hj x y ω ξ h k
    dsimp only
    rw [D.visible i hi j hj ω ξ h k]
  · intro i hi j hj
    simp_rw [History.sum]
    exact D.susceptibility i hi j hj
  intro ω i hi j hj
  have hp := (D.past i j ω).pos
  by_cases hz : 0 < i+j
  · have hf : first C i j = 0 := by unfold first; split_ifs <;> first | omega | rfl
    rw [hf,zero_add]
    exact D.insert i hi j hj hz ω
  have hi' : i = 0 := by omega
  have hj' : j = 0 := by omega
  subst i j
  rw [first,ite_eq_left rfl,ite_eq_left rfl]
  exact le_add_of_le_of_nonneg (D.firstPair ω)
    (tally_pos (U.patch_nonneg _ _) (V.patch_nonneg _ _) hp)

theorem BookE.ratio [Nonempty β] [Nonempty γ] (D : BookE U V C Z)
    (hA : 0 ≤ A) (hR : 0 < R) (hC : 0 ≤ C)
    (hb : (b:ℝ) ≤ R) (hb' : R ≤ ((b:ℝ)+1)^2) (hZ : ∀ ω i j, 0 < Z ω i j) :
    ∃ ω, quotient (Z ω) b ≤ Real.exp (C+20*C*A^2) := by
  obtain ⟨ω,hω⟩ := D.bound hA hR hC hb hb'
  exact ⟨ω,(ratio_exp b (hZ ω)).le.trans (Real.exp_le_exp.mpr hω)⟩

namespace Vessel
variable [DecidableEq ι] (P : Vessel ι) [Nonempty β] [Nonempty γ]
theorem chooseE (L : Sample n β → ℕ → Finset ι) (H : Sample m γ → ℕ → Finset ι)
    (D : BookE U V C (P.table L H))
    (I : β → Finset ι) (O : γ → Finset ι)
    (hI : ∀ y, (I y).Nonempty) (hO : ∀ z, (O z).Nonempty)
    (h₁ : ∀ w, L w 0 = ∅) (h₂ : ∀ w, H w 0 = ∅)
    (h₃ : ∀ w, I w.2 ⊆ L w (b+1)) (h₄ : ∀ w, O w.2 ⊆ H w (b+1))
    (h₅ : ∀ w u, Disjoint (L w (b+1)) (H u (b+1)))
    (hA : 0 ≤ A) (hR : 0 < R) (hC : 0 ≤ C)
    (hb : (b:ℝ) ≤ R) (hb' : R ≤ ((b:ℝ)+1)^2) :
    ∃ y z,P.logPair (I y) (O z) ≤ C+20*C*A^2 := by
  obtain ⟨ω,hω⟩ := D.bound hA hR hC hb hb'
  refine ⟨ω.1.2,ω.2.2,(P.enlarge (hI _) (h₃ ω.1) (hO _) (h₄ ω.2) (h₅ _ _)).trans ?_⟩
  simpa only [logCost,table,h₁,h₂,union_empty,empty_union,amount_zero,logPair] using hω

end Vessel
end Debye.Pins

