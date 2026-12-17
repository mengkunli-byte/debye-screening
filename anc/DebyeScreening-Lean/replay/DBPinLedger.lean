import DBPinContour

/-!
# From the local insertion hypotheses and anchored mean to the log ratio

The history contains no as-yet-unseen radius or anchor. Its susceptibility
is a single signed spatial average; the summability estimates do not need a
pointwise covariance majorant uniform over meshes or over pin histories.
-/
open Finset MeasureTheory
noncomputable section
namespace Debye.Pins

structure History (ι : Type) [Fintype ι] where
  B : RealBox ι
  h : B.Grounded
  scale : ι → ℝ
  nonneg : ∀ i, 0 ≤ scale i

variable {ι : Type} [Fintype ι] (P : History ι)

def History.kernel (x y : ι) :=
  P.scale x * P.scale y * fieldCov P.B.law x y

def History.meanSquare := ∫ x,(fieldSum P.scale x)^2 ∂P.B.law

lemma History.pos (x y : ι) : 0 ≤ P.kernel x y := by
  have := P.B.prob P.h
  exact mul_nonneg (mul_nonneg (P.nonneg _) (P.nonneg _))
    ((P.B.assoc P.h).fieldCov_nonneg (P.B.coord_L2 P.h) x y)

lemma History.sum : (∑ x,∑ y,P.kernel x y) = P.meanSquare := by
  have := P.B.prob P.h
  have hm : (∫ x,fieldSum P.scale x ∂P.B.law) = 0 := by
    rw [show fieldSum P.scale = fun x => ∑ i,P.scale i*x i from rfl,
      integral_finsetSum _ (fun i _ => ((P.B.coord_L2 P.h i).const_mul _).integrable
        (by norm_num))]
    simp [integral_const_mul,P.B.centered]
  unfold kernel
  rw [←fieldCov_sum (P.B.coord_L2 P.h),covar,hm,zero_mul,sub_zero]
  simp only [meanSquare,sq]

variable {β γ : Type} [Fintype β] [Fintype γ] {b n m : ℕ} {A R C : ℝ}

structure Book (U : Plan n β ι b A R) (V : Plan m γ ι b A R) (C : ℝ)
    (Z : Couple n m β γ → ℕ → ℕ → ℝ) where
  past : ℕ → ℕ → Couple n m β γ → History ι
  visible : ∀ i ≤ b, ∀ j ≤ b, ∀ ω ξ : Couple n m β γ,
    Past i ω.1 ξ.1 → Past j ω.2 ξ.2 → past i j ω = past i j ξ
  susceptibility : ∀ i ≤ b, ∀ j ≤ b, ∀ ω,
    (past i j ω).meanSquare ≤ total C R i j
  firstPair : ∀ ω, Entry (Z ω) C
  insert : ∀ i ≤ b, ∀ j ≤ b, 0 < i+j → ∀ ω,
    Contours (Z ω) i j (U.patch i ω.1) (V.patch j ω.2) (past i j ω).kernel

variable {U : Plan n β ι b A R} {V : Plan m γ ι b A R}
    {Z : Couple n m β γ → ℕ → ℕ → ℝ}

theorem Book.bound [Nonempty β] [Nonempty γ] (D : Book U V C Z)
    (hA : 0 ≤ A) (hR : 0 < R) (hC : 0 ≤ C)
    (hb : (b:ℝ) ≤ R) (hb' : R ≤ ((b:ℝ)+1)^2) :
    ∃ ω, logCost (Z ω) b ≤ C+20*C*A^2 := by
  apply anchors U V hA hR hC hb hb' Z (fun i j ω => (D.past i j ω).kernel)
  · exact fun _ _ _ _ _ => History.pos _
  · intro i hi j hj x y ω ξ h k
    dsimp only
    rw [D.visible i hi j hj ω ξ h k]
  · intro i hi j hj ω
    rw [History.sum]
    exact D.susceptibility i hi j hj ω
  intro ω i hi j hj
  have hp := (D.past i j ω).pos
  by_cases hz : 0 < i+j
  · have hf : first C i j = 0 := by unfold first; split_ifs <;> first | omega | rfl
    rw [hf,zero_add]
    exact (D.insert i hi j hj hz ω).pay hp
  have hi' : i = 0 := by omega
  have hj' : j = 0 := by omega
  subst i j
  rw [first,ite_eq_left rfl,ite_eq_left rfl]
  exact le_add_of_le_of_nonneg (D.firstPair ω).pay
    (tally_pos (U.patch_nonneg _ _) (V.patch_nonneg _ _) hp)

def quotient (Z : ℕ → ℕ → ℝ) (b : ℕ) :=
  Z (b+1) (b+1) * Z 0 0 / (Z 0 (b+1) * Z (b+1) 0)

lemma ratio_exp {Y : ℕ → ℕ → ℝ} (b : ℕ) (hY : ∀ i j, 0 < Y i j) :
    quotient Y b = Real.exp (logCost Y b) := by
  unfold quotient logCost
  rw [Real.exp_sub,Real.exp_sub,Real.exp_sub,Real.exp_log (hY _ _),
    Real.exp_log (hY _ _),Real.exp_log (hY _ _),Real.exp_log (hY _ _)]
  field_simp [(hY _ _).ne']

theorem Book.ratio [Nonempty β] [Nonempty γ] (D : Book U V C Z)
    (hA : 0 ≤ A) (hR : 0 < R) (hC : 0 ≤ C)
    (hb : (b:ℝ) ≤ R) (hb' : R ≤ ((b:ℝ)+1)^2) (hZ : ∀ ω i j, 0 < Z ω i j) :
    ∃ ω, quotient (Z ω) b ≤ Real.exp (C+20*C*A^2) := by
  obtain ⟨ω,hω⟩ := D.bound hA hR hC hb hb'
  exact ⟨ω,(ratio_exp b (hZ ω)).le.trans (Real.exp_le_exp.mpr hω)⟩

end Debye.Pins
