import DBGauge
import Mathlib.Tactic.Push

/-!
The chosen branch, its binary address, and its guaranteed density of
usable intervals. Only the binary address and the set of good levels
will have to be transmitted to the counting argument.
-/
noncomputable section
open Finset
namespace Debye.Cross

def half (r : ℕ) (b : Bool) := if b then r/2 else 0
def loc (a r : ℕ) (w : ℕ → Bool) : ℕ → ℕ
  | 0 => a
  | i+1 => loc a r w i + half (r/2^i) (w i)

lemma div_succ (r i : ℕ) : r / 2^(i+1) = (r/2^i)/2 := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

lemma div_pre (r i : ℕ) : r / 2^(i+1) = (r/2)/2^i := by
  rw [Nat.div_div_eq_div_mul, pow_succ']

lemma loc_pre (a r : ℕ) (w : ℕ → Bool) (b : Bool) (i : ℕ) :
    loc a r (fun j => if j = 0 then b else w (j-1)) (i+1) =
      loc (a+half r b) (r/2) w i := by
  induction i with
  | zero => simp [loc]
  | succ i ih =>
    rw [loc, ih, loc, div_pre]
    simp

lemma loc_sub (a r : ℕ) (w : ℕ → Bool) {i j : ℕ} (h : i ≤ j) :
    loc a r w i ≤ loc a r w j ∧
    loc a r w j + r/2^j ≤ loc a r w i + r/2^i := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ j h ih =>
    rw [loc, div_succ]
    refine ⟨ih.1.trans (Nat.le_add_right _ _), le_trans ?_ ih.2⟩
    have h₂ := Nat.div_mul_le_self (r/2^j) 2
    unfold half
    split <;> omega

lemma loc_agree (a r : ℕ) {w v : ℕ → Bool} (i : ℕ)
    (h : ∀ j < i, w j = v j) :
    loc a r w i = loc a r v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [loc, loc, h i (by omega), ih (fun j hj => h j (by omega))]

def bits (S : Finset ℕ) : ℕ → Bool := fun i => decide (i ∈ S)

namespace Gauge
variable (G : Gauge)

/-- Conditional-expectation choice of a path in the dyadic tree. -/
lemma branch (E : Finset Cell) {n a r : ℕ} (hr : 0 < r) (hd : 2^(n+G.K) ∣ r) :
    ∃ w : ℕ → Bool, ∃ S ⊆ range n,
      ((n:ℝ) ≤ S.card + G.reserve E n a r) ∧
      ∀ i ∈ S, G.Flat E (loc a r w i) (r/2^i) := by
  induction n generalizing a r with
  | zero => exact ⟨fun _ => false, ∅, empty_subset _, by simpa using G.reserve_nonneg E 0 a r,
      by simp⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := hd
    rw [Nat.succ_add, pow_succ', mul_assoc] at hu
    let b := 2^(n+G.K)*u
    change r = 2*b at hu
    subst r
    have hb : 0 < b := by omega
    have hbd : 2^(n+G.K) ∣ b := dvd_mul_right _ _
    have h₁ : 2^G.K ∣ 2*b := dvd_trans (pow_dvd_pow _ (by omega : G.K ≤ n+G.K))
      (dvd_trans hbd (dvd_mul_left _ _))
    have hchild : ∃ t : Bool, G.reserve E n (a+half (2*b) t) b + G.fee E a (2*b) ≤
        G.reserve E (n+1) a (2*b) := by
      have hp := G.pay E n a hb
      rcases le_total (G.reserve E n a b) (G.reserve E n (a+b) b) with h|h
      · exact ⟨false, by simp only [half, Bool.false_eq_true, ite_false, Nat.add_zero]; linarith⟩
      · exact ⟨true, by simp only [half, ite_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
                        linarith⟩
    obtain ⟨t,ht⟩ := hchild
    obtain ⟨w,S,hS,hs,hf⟩ := ih (a:=a+half (2*b) t) hb hbd
    let w' := fun j : ℕ => if j = 0 then t else w (j-1)
    let T := S.image Nat.succ
    have hT : T ⊆ range (n+1) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.succ_lt_succ (mem_range.mp (hS hi)))
    have hcard : T.card = S.card := card_image_of_injective _ Nat.succ_injective
    have hz : 0 ∉ T := by simp [T]
    have hff (j) (hj : j ∈ T) : G.Flat E (loc a (2*b) w' j) ((2*b)/2^j) := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      unfold w'
      rw [loc_pre, div_pre, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact hf i hi
    rcases lt_or_ge (G.fee E a (2*b)) 1 with hfee|hfee
    · refine ⟨w', insert 0 T, insert_subset (mem_range.mpr (by omega)) hT, ?_, ?_⟩
      · rw [card_insert_of_notMem hz, hcard]
        push_cast
        linarith [G.fee_nonneg E a (2*b) hr h₁]
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simpa only [loc, pow_zero, Nat.div_one] using G.fee_flat E hr h₁ hfee
        · exact hff j hj
    · refine ⟨w', T, hT, ?_, hff⟩
      rw [hcard]
      push_cast
      linarith

lemma budget {E : Finset Cell} (con : Connected E)
    {u v : Cell} (hu : u ∈ E) (hv : v ∈ E) {a r : ℕ} (ha : u.1 ≤ a)
    (hb : a+r ≤ v.1) (hr : 0 < r) (hE : 8*(E.card:ℝ) ≤ G.M*r)
    (n : ℕ) :
    G.reserve E n a r ≤ n/4 + G.d*(2*G.K) + G.w*G.M/8 := by
  have htv : steep E a r * r ≤ 2*(E.card:ℝ) := by
    rw [steep,add_mul,slope_mul _ _ hr,slope_mul _ _ hr]
    have h : up E (a+r) + dn E (a+r) ≤ up E a + dn E a + 2*(E.card:ℝ) := by
      unfold up dn
      exact_mod_cast envelope_variation con hu hv ha hb
    linarith
  have hst : steep E a r / G.M ≤ (1:ℝ)/4 := by
    apply (div_le_iff₀ G.Mpos).mpr
    apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hr : (0:ℝ)<r)).mp
    linarith
  have hclip : G.clip E a r ≤ 2*(G.K:ℝ) := by
    unfold clip
    linarith [(window_bounds (up_mono E) G.K a r).2, (window_bounds (dn_mono E) G.K a r).2]
  have hvv : (verts E G.η a r).card ≤ E.card := card_le_card (filter_subset _ _)
  have hw : G.w * (verts E G.η a r).card / r ≤ G.w*G.M/8 := by
    rw [div_le_iff₀ (by positivity)]
    have hh : ((verts E G.η a r).card:ℝ) ≤ E.card := by exact_mod_cast hvv
    linarith [mul_le_mul_of_nonneg_left hh G.wpos.le, mul_le_mul_of_nonneg_left hE G.wpos.le]
  unfold reserve
  linarith [mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left hclip G.dpos.le]

/-- There is a binary address witnessing a positive density of flat levels. -/
theorem many_flat {E : Finset Cell} (con : Connected E)
    {u v : Cell} (hu : u ∈ E) (hv : v ∈ E) {a r : ℕ} (ha : u.1 ≤ a)
    (hb : a+r ≤ v.1) (hr : 0 < r) (hE : 8*(E.card:ℝ) ≤ G.M*r)
    (n : ℕ) (hn : G.d*(2*G.K) + G.w*G.M/8 ≤ n/4) (hd : 2^(n+G.K) ∣ r) :
    ∃ W ⊆ range n, ∃ S ⊆ range n, n ≤ 2*S.card ∧
      ∀ i ∈ S, G.Flat E (loc a r (bits W) i) (r/2^i) := by
  obtain ⟨w, S, hS, hs, hf⟩ := G.branch E (a:=a) hr hd
  let W := (range n).filter fun i => w i
  refine ⟨W, filter_subset _ _, S, hS, ?_, ?_⟩
  · have hh : (n:ℝ) ≤ 2*S.card := by linarith [G.budget con hu hv ha hb hr hE n]
    exact_mod_cast hh
  · intro i hi
    have ha' : ∀ j < i, bits W j = w j := by
      intro j hj
      have hh : j ∈ range n := mem_range.mpr (hj.trans (mem_range.mp (hS hi)))
      simp [W, bits, hh]
    rw [loc_agree a r i ha']
    exact hf i hi

end Gauge
end Debye.Cross
