import DBSlope

/-!
# A dyadic chain with many flat scales and few competing cells

The charge for other visits is placed in a dyadic annulus in height
above the graph, not in a geometric tube in the plane. This makes
parent and child charges disjoint, even when the walk doubles back.
-/

noncomputable section
open Finset
namespace Debye.Cross

def up (E : Finset Cell) (i : ℕ) : ℝ := ↑(climb E i)
def dn (E : Finset Cell) (i : ℕ) : ℝ := ↑(descent E i)
def height (E : Finset Cell) (i : ℕ) : ℝ := ↑(floorY E i)
def gap (E : Finset Cell) (z : Cell) : ℝ := (z.2:ℝ)-height E z.1

lemma up_mono (E : Finset Cell) : Monotone (up E) :=
  fun _ _ h => Nat.cast_le.mpr (climb_mono E h)
lemma dn_mono (E : Finset Cell) : Monotone (dn E) :=
  fun _ _ h => Nat.cast_le.mpr (descent_mono E h)

lemma height_eq (E : Finset Cell) (i : ℕ) :
    height E i = height E 0 + up E i - dn E i := floorY_eq E i

def verts (E : Finset Cell) (η : ℝ) (a r : ℕ) :=
  E.filter fun z => a ≤ z.1 ∧ z.1 < a+r ∧ gap E z ≤ 8*η*r

def extra (E : Finset Cell) (η : ℝ) (a r : ℕ) :=
  (verts E η a r).filter fun z => 5*η*r ≤ gap E z

lemma vert_count (E : Finset Cell) {η : ℝ} (hη : 0 < η) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (verts E η a b).card + (verts E η (a+b) b).card + (extra E η a (2*b)).card ≤
        (verts E η a (2*b)).card := by
  have hd : Disjoint (verts E η a b) (verts E η (a+b) b) := by
    rw [disjoint_left]
    intro z hz hz'
    exact (not_lt.mpr (mem_filter.mp hz').2.1) (mem_filter.mp hz).2.2.1
  have hh : Disjoint (verts E η a b ∪ verts E η (a+b) b) (extra E η a (2*b)) := by
    rw [disjoint_left]
    intro z hz hx
    have hx' := (mem_filter.mp hx).2
    push_cast at hx'
    have hz' : gap E z ≤ 8*η*b := by
      rcases mem_union.mp hz with hz|hz <;> exact (mem_filter.mp hz).2.2.2
    nlinarith [show 0 < η*(b:ℝ) by positivity]
  rw [← card_union_of_disjoint hd, ← card_union_of_disjoint hh]
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with hz|hz
  · rcases mem_union.mp hz with hz|hz <;>
      obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_filter.mp hz <;>
      exact mem_filter.mpr ⟨h₁, by omega, by omega, h₄.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (show b ≤ 2*b by omega)) (by positivity))⟩
  · exact (mem_filter.mp hz).1

structure Gauge where
  M : ℝ
  η : ℝ
  K : ℕ
  Mpos : 0 < M
  ηpos : 0 < η
  mesh : 4*M ≤ η*2^K

namespace Gauge
variable (G : Gauge)

def c := 8*(1+G.M) / G.η
def d := 8*coeff G.M G.c / G.η
def w := 2*(1+G.M) / G.η

lemma cpos : 0 < G.c := by have := G.ηpos; have := G.Mpos; unfold c; positivity
lemma dpos : 0 < G.d := by have := G.ηpos; have := G.cpos; have := G.Mpos; unfold d coeff; positivity
lemma wpos : 0 < G.w := by have := G.ηpos; have := G.Mpos; unfold w; positivity

def steep (E : Finset Cell) (a r : ℕ) :=
  slope (up E) a r + slope (dn E) a r

def cash (E : Finset Cell) (a r : ℕ) :=
  credit (up E) G.K a r + credit (dn E) G.K a r

def clip (E : Finset Cell) (a r : ℕ) :=
  window (up E) G.K a r + window (dn E) G.K a r

def fee (E : Finset Cell) (a r : ℕ) :=
  steep E a r / G.M + G.d * G.cash E a r + G.w * (extra E G.η a r).card / r

def reserve (E : Finset Cell) (n a r : ℕ) :=
  n * (steep E a r / G.M) + G.d * G.clip E a r + G.w * (verts E G.η a r).card / r

lemma steep_nonneg (E : Finset Cell) (a r : ℕ) : 0 ≤ steep E a r :=
  add_nonneg (slope_nonneg (up_mono E) a r) (slope_nonneg (dn_mono E) a r)

lemma cash_nonneg (E : Finset Cell) (a r : ℕ) (hr : 0 < r) (hd : 2^G.K ∣ r) :
    0 ≤ G.cash E a r :=
  add_nonneg (sub_nonneg.mpr (level_mono (up_mono E) _ _ _ hr hd))
    (sub_nonneg.mpr (level_mono (dn_mono E) _ _ _ hr hd))

lemma fee_nonneg (E : Finset Cell) (a r : ℕ) (hr : 0 < r) (hd : 2^G.K ∣ r) :
    0 ≤ G.fee E a r := by
  have := G.dpos
  have := G.wpos
  have := G.Mpos
  have := G.cash_nonneg E a r hr hd
  have := steep_nonneg E a r
  unfold fee
  positivity

lemma reserve_nonneg (E : Finset Cell) (n a r : ℕ) : 0 ≤ G.reserve E n a r := by
  have := G.dpos
  have := G.wpos
  have := G.Mpos
  have := steep_nonneg E a r
  have : 0 ≤ G.clip E a r := add_nonneg (window_bounds (up_mono E) _ _ _).1
    (window_bounds (dn_mono E) _ _ _).1
  unfold reserve
  positivity

lemma pay (E : Finset Cell) (n a : ℕ) {b : ℕ} (hb : 0 < b) :
    (G.reserve E n a b + G.reserve E n (a+b) b)/2 + G.fee E a (2*b) ≤
    G.reserve E (n+1) a (2*b) := by
  have hcnt : ((verts E G.η a b).card:ℝ) + (verts E G.η (a+b) b).card +
      (extra E G.η a (2*b)).card ≤ (verts E G.η a (2*b)).card := by
    exact_mod_cast vert_count E G.ηpos a hb
  have hm := mul_le_mul_of_nonneg_left hcnt
    (show 0 ≤ G.w / (2*(b:ℝ)) by have := G.wpos; positivity)
  unfold reserve fee steep clip cash
  rw [slope_double _ _ hb, slope_double _ _ hb, window_gain, window_gain]
  push_cast
  linear_combination hm

structure Flat (E : Finset Cell) (a r : ℕ) : Prop where
  slope_le : |slope (height E) a r| ≤ G.M
  line : ∀ x : ℕ, a ≤ x → x ≤ a+r →
    |err (height E) a x (slope (height E) a r)| ≤ G.η*r
  thin : 2*(1+G.M)*(extra E G.η a r).card < G.η*r

lemma linearise {f : ℕ → ℝ} (hf : Monotone f) {a r : ℕ} (hr : 0 < r)
    (hd : 2^G.K ∣ r) (hs : slope f a r ≤ G.M) (hh : G.d * credit f G.K a r ≤ 1)
    {x : ℕ} (hx : a ≤ x) (hx' : x ≤ a+r) :
    |err f a x (slope f a r)| ≤ G.η*r/2 := by
  have hη := G.ηpos
  have hm := G.Mpos
  have hc : 1+G.M ≤ (G.η/8)*G.c := by unfold c; field_simp; linarith
  have hg := err_all hf G.K a r x hr hd (slope_nonneg hf a r) hs G.cpos.le
    (by positivity : 0 ≤ G.η/8) hc hx hx'
  have hgain : coeff G.M G.c * excess f G.K a r (slope f a r) ≤ G.η/8 := by
    unfold d at hh
    unfold excess
    rw [sub_self, zero_div, add_zero]
    change coeff G.M G.c * credit f G.K a r ≤ G.η/8
    rw [div_mul_eq_mul_div, div_le_iff₀ hη] at hh
    linarith
  have hmesh : (r:ℝ)*slope f a r / 2^G.K ≤ (r:ℝ)*G.η/4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left
      (show 4*slope f a r ≤ G.η*2^G.K by linarith [G.mesh]) (Nat.cast_nonneg (α:=ℝ) r)]
  linarith only [hg, mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α:=ℝ) r), hmesh]

lemma fee_flat (E : Finset Cell) {a r : ℕ} (hr : 0 < r)
    (hd : 2^G.K ∣ r) (hfee : G.fee E a r < 1) : G.Flat E a r := by
  have h₁ := steep_nonneg E a r
  have h₂ := G.cash_nonneg E a r hr hd
  have h₃ : 0 ≤ G.w*(extra E G.η a r).card / r := by have := G.wpos; positivity
  have h₄ := mul_nonneg G.dpos.le h₂
  have h₅ := div_nonneg h₁ G.Mpos.le
  have hu := slope_nonneg (up_mono E) a r
  have hv := slope_nonneg (dn_mono E) a r
  have heq : slope (height E) a r = slope (up E) a r - slope (dn E) a r := by
    unfold slope
    rw [height_eq E (a+r), height_eq E a]
    ring
  unfold fee at hfee
  have hst : steep E a r ≤ G.M := by
    apply (div_le_one G.Mpos).mp
    linarith
  unfold steep at hst
  refine ⟨by rw [heq, abs_le]; constructor <;> linarith, ?_, ?_⟩
  · intro x hx hx'
    have hc : G.d * G.cash E a r ≤ 1 := by linarith
    unfold cash at hc
    rw [mul_add] at hc
    have hu' : 0 ≤ G.d * credit (up E) G.K a r :=
      mul_nonneg G.dpos.le (sub_nonneg.mpr (level_mono (up_mono E) _ _ _ hr hd))
    have hv' : 0 ≤ G.d * credit (dn E) G.K a r :=
      mul_nonneg G.dpos.le (sub_nonneg.mpr (level_mono (dn_mono E) _ _ _ hr hd))
    have ha := G.linearise (up_mono E) hr hd (by linarith : slope (up E) a r ≤ G.M)
      (by linarith) hx hx'
    have hb := G.linearise (dn_mono E) hr hd (by linarith : slope (dn E) a r ≤ G.M)
      (by linarith) hx hx'
    rw [show err (height E) a x (slope (height E) a r) =
      err (up E) a x (slope (up E) a r) - err (dn E) a x (slope (dn E) a r) by
        unfold err; rw [height_eq E x, height_eq E a, heq]; ring]
    exact (abs_sub _ _).trans (by linarith)
  · have h : G.w*(extra E G.η a r).card / r < 1 := by linarith
    rw [div_lt_one (by positivity)] at h
    unfold w at h
    rw [div_mul_eq_mul_div, div_lt_iff₀ G.ηpos] at h
    linarith

end Gauge
end Debye.Cross
