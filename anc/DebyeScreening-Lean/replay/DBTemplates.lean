import DBStations
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

/-!
# A finite deterministic cover by separated crossing templates

One common rounded ordinate for the chain, and only one slope label per
level. The entropy cost of an L-step chain is at most H·(8P)^L.
-/
noncomputable section
open Finset
namespace Debye.Cross

abbrev Position := ℕ × Fin 4
abbrev Code (H P L : ℕ) :=
  Finset ℕ × Finset ℕ × Fin (H * 2^L) × (Fin L → Fin P)

def codes (H P L : ℕ) : Finset (Code H P L) :=
  (range L).powerset ×ˢ (range L).powerset ×ˢ univ ×ˢ univ

def tests {H P L : ℕ} (C : Code H P L) := C.2.1 ×ˢ (univ : Finset (Fin 4))

lemma code_count (H P L : ℕ) : (codes H P L).card = H*(8*P)^L := by
  simp only [codes, card_product, card_powerset, card_range,
    card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [show (8:ℕ)=2*2*2 by decide, mul_pow, mul_pow, mul_pow]
  ring

lemma test_count {H P L : ℕ} (C : Code H P L) : (tests C).card = C.2.1.card * 4 := by
  rw [tests, card_product, card_univ, Fintype.card_fin]

lemma rounded {p : ℕ} {x d : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hxp : x < p*d) :
    ∃ i : Fin p, |(i.val:ℝ)*d-x| ≤ d := by
  have hn := div_nonneg hx hd.le
  have hl := Nat.floor_le hn
  have hh := Nat.lt_floor_add_one (x/d)
  have hm := (Nat.floor_lt hn).mpr ((div_lt_iff₀ hd).mpr hxp)
  refine ⟨⟨⌊x/d⌋₊,hm⟩,?_⟩
  change |(⌊x/d⌋₊:ℝ)*d-x| ≤ d
  rw [abs_le]
  constructor <;> linarith [(le_div_iff₀ hd).mp hl, (div_lt_iff₀ hd).mp hh]

namespace Gauge
variable (G : Gauge)
def yr (r L : ℕ) := G.η*((r/2^L:ℕ):ℝ)
def ys {H P L : ℕ} (r : ℕ) (C : Code H P L) := C.2.2.1.val * G.yr r L
def sn {P L : ℕ} (s : Fin L → Fin P) (i : ℕ) : ℝ :=
  if hi : i < L then (s ⟨i,hi⟩).val * G.η - G.M else 0
def decode {H P L : ℕ} (a r : ℕ) (C : Code H P L) (z : Position) : Strip :=
  stripAt a r (bits C.1) L (G.ys r C) (G.sn C.2.2.2) z.1 z.2

structure Ready (r H P L : ℕ) : Prop where
  small : G.η ≤ 1/2000
  fine : 2*(1+G.M) ≤ G.yr r L
  reserve : G.d*(2*G.K) + G.w*G.M/8 ≤ L/4
  divisible : 2^(L+G.K) ∣ r
  slopes : 2*G.M < P*G.η

variable {G} {a r H P L : ℕ}

lemma Ready.lower (hr : G.Ready r H P L) {i : ℕ} (hi : i ≤ L) :
    2000 ≤ r/2^i ∧ G.yr r L ≤ G.η*((r/2^i:ℕ):ℝ) := by
  have h := Nat.div_le_div_left (a:=r) (Nat.pow_le_pow_right (by decide : 0<2) hi)
    (by positivity)
  have h' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) G.ηpos.le
  refine ⟨?_, h'⟩
  have hb : (2000:ℝ) ≤ ↑(r/2^i:ℕ) := by
    have hd := hr.fine
    unfold yr at hd
    linarith [G.Mpos, mul_le_mul_of_nonneg_right hr.small
      (Nat.cast_nonneg (α:=ℝ) (r/2^i))]
  exact_mod_cast hb

lemma Ready.separated (hr : G.Ready r H P L) (a : ℕ)
    (C : Code H P L) (hC : C ∈ codes H P L)
    {i j : Position} (hi : i ∈ tests C) (hj : j ∈ tests C) (hn : i ≠ j) :
    (G.decode a r C i).Apart (G.decode a r C j) := by
  have hS : C.2.1 ⊆ range L :=
    mem_powerset.mp (mem_product.mp (mem_product.mp hC).2).1
  have hl (x : Position) (hx : x ∈ tests C) : 2000 ≤ r/2^x.1 :=
    (hr.lower (mem_range.mp (hS (mem_product.mp hx).1)).le).1
  exact apart_ne _ _ _ _ _ _ hn (hl i hi) (hl j hj)

lemma slope_grid (hr : G.Ready r H P L)
    {S : Finset ℕ} (hS : S ⊆ range L) (f : ℕ → ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ G.M) :
    ∃ s : Fin L → Fin P, ∀ i ∈ S, |G.sn s i-f i| ≤ G.η := by
  have hp : 0 < P := by
    by_contra! hx
    have hz := hr.slopes
    rw [show P=0 by omega, Nat.cast_zero, zero_mul] at hz
    linarith [G.Mpos]
  have aux (i : Fin L) : ∃ u : Fin P, i.val ∈ S →
      |(u.val:ℝ)*G.η-G.M-f i.val| ≤ G.η := by
    by_cases h : i.val ∈ S
    · have h0 := abs_le.mp (hf i.val h)
      obtain ⟨u,hu⟩ := rounded (p:=P) G.ηpos (show 0 ≤ f i.val + G.M by linarith)
        (by linarith [hr.slopes])
      exact ⟨u,fun _ => by rw [show (u.val:ℝ)*G.η-G.M-f i.val =
        (u.val:ℝ)*G.η-(f i.val+G.M) by ring]; exact hu⟩
    · exact ⟨⟨0,hp⟩,fun hh => False.elim (h hh)⟩
  choose s hs using aux
  refine ⟨s,fun i hi => ?_⟩
  have hl := mem_range.mp (hS hi)
  simp only [sn, hl, ↓reduceDIte]
  exact hs ⟨i,hl⟩ hi

/-- Every short open walk spanning this root interval witnesses a template.
The walk is a trace in unit cells, with star steps and arbitrary revisits. -/
theorem Ready.template (hr : G.Ready r H P L) {w : ℕ → Cell} {n : ℕ}
    (hw : Walk w n) {u v : Cell} (hu : u ∈ Active w n) (hv : v ∈ Active w n)
    (ha : u.1 ≤ a) (hb : a+r ≤ v.1)
    (hE : 8*((Active w n).card:ℝ) ≤ G.M*r)
    (hmax : ∀ z ∈ Active w n, (z.2:ℝ) < H*(G.η*r)) :
    ∃ C ∈ codes H P L, 2*L ≤ (tests C).card ∧
      ∀ z ∈ tests C, (G.decode a r C z).Crossed G.η w n := by
  let E := Active w n
  have hcon : Connected E := connected_walk w n hw
  have hr0 : 0 < r := by
    have h := (hr.lower (Nat.zero_le L)).1
    simp at h
    omega
  obtain ⟨W,hW,S,hS,hh,hg⟩ :=
    G.many_flat hcon hu hv ha hb hr0 hE L hr.reserve hr.divisible
  let q := loc a r (bits W)
  let x := q L
  have hsub (i) (hi : i ≤ L) : a ≤ q i ∧ q i + r/2^i ≤ a+r ∧
      q i ≤ x ∧ x ≤ q i + r/2^i := by
    have h₁ := loc_sub a r (bits W) (Nat.zero_le i)
    rw [loc, pow_zero, Nat.div_one] at h₁
    have h₂ := loc_sub a r (bits W) hi
    exact ⟨h₁.1,h₁.2,h₂.1,(Nat.le_add_right _ _).trans h₂.2⟩
  have hx : (x, floorY E x) ∈ E := by
    have h := hsub L le_rfl
    change a ≤ x ∧ x+r/2^L ≤ a+r ∧ _ at h
    exact hcon.over hu hv (by omega) (by omega)
  have hvx : height E x < H*(G.η*r) := hmax _ hx
  have hstep : G.yr r L * (2:ℝ)^L = G.η*r := by
    have hdiv := dvd_trans (pow_dvd_pow 2 (show L ≤ L+G.K by omega)) hr.divisible
    have hmul : (2:ℝ)^L*((r/2^L:ℕ):ℝ) = r := by exact_mod_cast Nat.mul_div_cancel' hdiv
    unfold yr
    rw [mul_right_comm, mul_assoc, hmul]
  have hpos : 0 < G.yr r L := by linarith [hr.fine,G.Mpos]
  obtain ⟨b,hb'⟩ := rounded (p:=H*2^L) hpos (show 0 ≤ height E x from Nat.cast_nonneg _)
    (by push_cast; rw [mul_assoc, mul_comm ((2:ℝ)^L), hstep]; exact hvx)
  let f := fun i => slope (height E) (q i) (r/2^i)
  obtain ⟨s,hs⟩ := slope_grid hr hS f (fun i hi => (hg i hi).slope_le)
  let C : Code H P L := (W,S,b,s)
  refine ⟨C,?_,?_,?_⟩
  · exact mem_product.mpr ⟨mem_powerset.mpr hW,mem_product.mpr
      ⟨mem_powerset.mpr hS,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩⟩
  · rw [test_count]
    change 2*L ≤ S.card*4
    omega
  · rintro ⟨i,k⟩ hit
    have hi : i ∈ S := (mem_product.mp hit).1
    have hl := (mem_range.mp (hS hi)).le
    have hu' := hsub i hl
    exact (hg i hi).crossed hw hr.small (hr.fine.trans (hr.lower hl).2) (hr.lower hl).1
      hu hv (ha.trans hu'.1) (hu'.2.1.trans hb) hu'.2.2.1 hu'.2.2.2
      (hb'.trans (hr.lower hl).2) (hs i hi) (bits W i) k

end Gauge
end Debye.Cross
