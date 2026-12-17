import DBPinRelease
import DBPinLedger

/-! The free constant is divided out **once**, not twice.  No
asymptotic mass limit is needed for monotonicity of the corrected cost:
all four real pin tables used in that comparison have a nonempty pin.
-/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox

structure Vessel (ι : Type) [DecidableEq ι] [Fintype ι] where
  B : RealBox ι
  pos : ∀ i,0 ≤ B.activity i
  interior : ∀ I : Finset ι, I.Nonempty → Admits B Iᶜ
  /-- The actual real or fundamental-domain integral is used here. -/
  free : ℝ
  good : 0 < free

namespace Vessel
variable {ι : Type} [DecidableEq ι] [Fintype ι] (P : Vessel ι)
    {I J O : Finset ι}

def massive (B : RealBox ι) (h : B.Grounded) (ha : ∀ i, 0 ≤ B.activity i) : Vessel ι :=
  ⟨B,ha,fun _ _ => admits_all h _, B.Z,B.Z_pos h⟩

def amount (I : Finset ι) := if I = ∅ then P.free else fibre P.B Iᶜ 0

lemma amount_pos (I : Finset ι) : 0 < P.amount I := by
  unfold amount
  split
  · exact P.good
  · next he => exact (P.interior I (nonempty_iff_ne_empty.mpr he)).pos P.pos 0

lemma amount_of (h : I.Nonempty) : P.amount I = fibre P.B Iᶜ 0 := ite_eq_right h.ne_empty

lemma amount_zero : P.amount ∅ = P.free := ite_eq_left rfl

lemma monotone (hi : I.Nonempty) (hj : I ⊆ J) (hd : Disjoint J O) :
    P.amount (I ∪ O) * P.amount J ≤ P.amount I * P.amount (J ∪ O) := by
  have hj' := hi.mono hj
  rw [P.amount_of (hi.mono subset_union_left),P.amount_of hj',P.amount_of hi,
    P.amount_of (hj'.mono subset_union_left)]
  let U := (J ∪ O)ᶜ
  have hh : ∀ i ∈ J,i ∉ O := fun _ h => disjoint_left.mp hd h
  have h₁ : U ∪ O = Jᶜ := by
    ext i
    simp only [U,mem_union,mem_compl]
    grind
  have h₂ : U ∪ (J \ I) = (I ∪ O)ᶜ := by
    ext i
    have hji : i ∈ I → i ∈ J := fun he => hj he
    simp only [U,mem_union,mem_compl,mem_sdiff]
    grind
  have h₃ : U ∪ O ∪ (J \ I) = Iᶜ := by
    rw [h₁]
    ext i
    have hji : i ∈ I → i ∈ J := fun he => hj he
    simp only [mem_union,mem_compl,mem_sdiff]
    grind
  have h₄ : Disjoint U O := by
    apply disjoint_left.mpr
    simp only [U,mem_compl,mem_union]
    grind
  have h₅ : Disjoint (U ∪ O) (J \ I) := by
    rw [h₁]
    apply disjoint_left.mpr
    simp only [mem_compl,mem_sdiff]
    grind
  have h : Admits P.B (U ∪ O ∪ (J \ I)) := h₃ ▸ P.interior I hi
  have ht := h.pair_order P.pos h₄ h₅
  rw [h₃,h₂,h₁] at ht
  exact ht

def logPair (I O : Finset ι) :=
  Real.log (P.amount (I ∪ O)) - Real.log (P.amount O) -
    (Real.log (P.amount I) - Real.log P.free)

lemma swap (I O : Finset ι) : P.logPair I O = P.logPair O I := by
  unfold logPair
  rw [union_comm]
  ring

lemma log_le (hi : I.Nonempty) (hj : I ⊆ J) (hd : Disjoint J O) :
    P.logPair I O ≤ P.logPair J O := by
  have h := Real.log_le_log (mul_pos (P.amount_pos _) (P.amount_pos _)) (P.monotone hi hj hd)
  rw [Real.log_mul (P.amount_pos _).ne' (P.amount_pos _).ne',
    Real.log_mul (P.amount_pos _).ne' (P.amount_pos _).ne'] at h
  unfold logPair
  linarith

theorem enlarge {M : Finset ι} (hi : I.Nonempty) (hj : I ⊆ J)
    (ho : O.Nonempty) (hm : O ⊆ M) (hd : Disjoint J M) :
    P.logPair I O ≤ P.logPair J M := by
  apply (P.log_le hi hj (disjoint_of_subset_right hm hd)).trans
  rw [P.swap J O,P.swap J M]
  exact P.log_le ho hm hd.symm

variable {β γ : Type} [Fintype β] [Fintype γ] [Nonempty β] [Nonempty γ]
    {b n m : ℕ} {A R C : ℝ} {U : Plan n β ι b A R} {V : Plan m γ ι b A R}

def table (L : Sample n β → ℕ → Finset ι) (H : Sample m γ → ℕ → Finset ι)
    (ω : Couple n m β γ) (i j : ℕ) :=
  P.amount (L ω.1 i ∪ H ω.2 j)

theorem choose (L : Sample n β → ℕ → Finset ι) (H : Sample m γ → ℕ → Finset ι)
    (D : Book U V C (P.table L H))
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
