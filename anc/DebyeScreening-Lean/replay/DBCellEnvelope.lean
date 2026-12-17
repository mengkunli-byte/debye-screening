import DBRatioBase
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# Connected cell sets: variation of the lower envelope

A path is observed through half-open unit cells only. The order of visits can
be arbitrary, and diagonals are allowed. This is a finite coarea lemma, not
a replacement of fine open paths by coarse connectivity.
-/
open Finset
noncomputable section
namespace Debye.Cross

abbrev Cell := ℕ × ℕ

def Adj (p q : Cell) : Prop :=
  p.1 ≤ q.1 + 1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 ≤ q.2 + 1 ∧ q.2 ≤ p.2 + 1

def Connected (E : Finset Cell) : Prop :=
  ∀ P : Cell → Prop, ∀ u ∈ E, ∀ v ∈ E, P u → ¬ P v →
    ∃ x ∈ E, ∃ y ∈ E, P x ∧ ¬ P y ∧ Adj x y

/-- It suffices that a finite nearest/star walk visits the set. -/
lemma connected_walk (w : ℕ → Cell) (n : ℕ)
    (h : ∀ i < n, Adj (w i) (w (i+1))) :
    Connected ((range (n+1)).image w) := by
  intro P u hu v hv pu pv
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
  by_contra hno
  have hm (k : ℕ) (hk : k ≤ n) : w k ∈ (range (n+1)).image w :=
    mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩
  have hsame (k : ℕ) (hk : k < n) : P (w k) ↔ P (w (k+1)) := by
    have ha := h k hk
    constructor
    · intro hpk
      by_contra hc
      exact hno ⟨_, hm k hk.le, _, hm (k+1) hk, hpk, hc, ha⟩
    · intro hpk
      by_contra hc
      exact hno ⟨_, hm (k+1) hk, _, hm k hk.le, hpk, hc, ha.2.1, ha.1, ha.2.2.2, ha.2.2.1⟩
  have h0 (k : ℕ) (hk : k ≤ n) : P (w 0) ↔ P (w k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (hsame k hk)
  exact pv ((h0 j (mem_range.mp hj |> Nat.le_of_lt_succ)).mp
    ((h0 i (mem_range.mp hi |> Nat.le_of_lt_succ)).mpr pu))

def floorY (E : Finset Cell) (x : ℕ) : ℕ :=
  sInf {y : ℕ | (x,y) ∈ E}

lemma floorY_le {E : Finset Cell} {z : Cell} (hz : z ∈ E) :
    floorY E z.1 ≤ z.2 := Nat.sInf_le (s := {y : ℕ | (z.1,y) ∈ E}) hz

lemma floorY_mem {E : Finset Cell} {x : ℕ} (hx : ∃ y, (x,y) ∈ E) :
    (x, floorY E x) ∈ E := Nat.sInf_mem (s := {y : ℕ | (x,y) ∈ E}) hx

lemma Connected.over {E : Finset Cell} (con : Connected E) {u v : Cell}
    (hu : u ∈ E) (hv : v ∈ E) {x : ℕ} (hx : u.1 ≤ x) (hx' : x ≤ v.1) :
    (x, floorY E x) ∈ E := by
  apply floorY_mem
  rcases eq_or_lt_of_le hx with h | h
  · exact ⟨u.2, h ▸ hu⟩
  obtain ⟨a, _, b, hb, ha, hh, had⟩ :=
    con (fun z => z.1 < x) u hu v hv h (not_lt.mpr hx')
  change a.1 < x at ha
  change ¬ b.1 < x at hh
  have : b.1 = x := by have := had.2.1; omega
  exact ⟨b.2, this ▸ hb⟩

def Below (E : Finset Cell) (x h y : ℕ) : Prop :=
  ∀ z : ℕ, min x y ≤ z → z ≤ max x y → floorY E z ≤ h

lemma Connected.level {E : Finset Cell} (con : Connected E) {x w h : ℕ}
    (hx : (x, floorY E x) ∈ E) (hw : (w, floorY E w) ∈ E)
    (hx' : floorY E x ≤ h) (hw' : h < floorY E w) :
    ∃ z ∈ E, z.2 = h ∧ Below E x h z.1 := by
  obtain ⟨a, ha, b, hb, ⟨h₁,h₂⟩, hn, hab⟩ :=
    con (fun z => z.2 ≤ h ∧ Below E x h z.1) _ hx _ hw
      ⟨hx', fun i hi hi' => by
        change min x x ≤ i at hi
        change i ≤ max x x at hi'
        rwa [show i = x by omega]⟩ (fun h₀ => (not_le.mpr hw') h₀.1)
  refine ⟨a, ha, ?_, h₂⟩
  rcases hab with ⟨hA,hB,hC,hD⟩
  by_contra he
  have hy : b.2 ≤ h := by omega
  apply hn
  refine ⟨hy, fun z hz hz' => ?_⟩
  by_cases hzb : z = b.1
  · rw [hzb]
    exact (floorY_le hb).trans hy
  exact h₂ z (by omega) (by omega)

def marks (E : Finset Cell) (base far : ℕ → ℕ) (a b : ℕ) :=
  (Ico a b).sigma fun i => Ico (floorY E (base i)) (floorY E (far i))

lemma charge (E : Finset Cell) (con : Connected E) (base far : ℕ → ℕ) (a b : ℕ)
    (hmem : ∀ i ∈ Ico a b,
      (base i, floorY E (base i)) ∈ E ∧ (far i, floorY E (far i)) ∈ E)
    (hsep : ∀ i j : ℕ, i < j → (base i ≤ far i ∧ far i ≤ base j) ∨
        (base i ≤ far j ∧ far j ≤ base j)) :
    (∑ i ∈ Ico a b, (floorY E (far i) - floorY E (base i))) ≤ E.card := by
  let S := marks E base far a b
  have h (t : Sigma (fun _ : ℕ => ℕ)) (ht : t ∈ S) :
      ∃ z ∈ E, z.2 = t.2 ∧ Below E (base t.1) t.2 z.1 := by
    obtain ⟨hi,hy⟩ := mem_sigma.mp ht
    exact con.level (hmem t.1 hi).1 (hmem t.1 hi).2 (mem_Ico.mp hy).1 (mem_Ico.mp hy).2
  choose! z hz hy hlow using h
  have ordered (t s : Sigma (fun _ : ℕ => ℕ)) (ht : t ∈ S) (hs : s ∈ S) (he : z t = z s)
      (hlt : t.1 < s.1) : False := by
    have he' : t.2 = s.2 := by rw [← hy _ ht, he, hy _ hs]
    have h₁ := hlow _ ht
    rw [he, he'] at h₁
    have h₂ := hlow _ hs
    rcases hsep t.1 s.1 hlt with ⟨hu,hv⟩|⟨hu,hv⟩
    · have hhigh := (mem_Ico.mp (mem_sigma.mp ht).2).2
      have hc : floorY E (far t.1) ≤ s.2 := by
        rcases le_total (far t.1) (z s).1 with hle|hle
        · exact h₁ _ (by omega) (by omega)
        · exact h₂ _ (by omega) (by omega)
      omega
    · have hhigh := (mem_Ico.mp (mem_sigma.mp hs).2).2
      have hc : floorY E (far s.1) ≤ s.2 := by
        rcases le_total (far s.1) (z s).1 with hle|hle
        · exact h₁ _ (by omega) (by omega)
        · exact h₂ _ (by omega) (by omega)
      omega
  have hcard : S.card ≤ E.card := by
    apply card_le_card_of_injOn z (fun t ht => hz t ht)
    intro t ht s hs he
    have hh : t.2 = s.2 := by rw [← hy _ ht, he, hy _ hs]
    exact Sigma.ext (le_antisymm (not_lt.mp (ordered s t hs ht he.symm))
      (not_lt.mp (ordered t s ht hs he))) (heq_of_eq hh)
  simpa only [S, marks, card_sigma, Nat.card_Ico] using hcard

def climb (E : Finset Cell) (x : ℕ) : ℕ :=
  ∑ i ∈ range x, (floorY E (i+1) - floorY E i)

def descent (E : Finset Cell) (x : ℕ) : ℕ :=
  ∑ i ∈ range x, (floorY E i - floorY E (i+1))

theorem envelope_variation {E : Finset Cell} (con : Connected E) {u v : Cell}
    (hu : u ∈ E) (hv : v ∈ E) {a b : ℕ} (ha : u.1 ≤ a) (hb : b ≤ v.1) :
    climb E b + descent E b ≤ climb E a + descent E a + 2 * E.card := by
  by_cases hab : a ≤ b
  · have hm (i : ℕ) (hi : i ∈ Ico a b) :=
      And.intro (con.over hu hv (x:=i) (by have := mem_Ico.mp hi; omega)
        (by have := mem_Ico.mp hi; omega))
        (con.over hu hv (x:=i+1) (by have := mem_Ico.mp hi; omega)
        (by have := mem_Ico.mp hi; omega))
    have h₁ := charge E con id Nat.succ a b hm (fun i j hij => Or.inl ⟨Nat.le_succ i, hij⟩)
    have h₂ := charge E con Nat.succ id a b (fun i hi => (hm i hi).symm)
      (fun i j hij => Or.inr ⟨hij, Nat.le_succ j⟩)
    have hm₁ := sum_range_add_sum_Ico (f:=fun i => (floorY E (i+1) - floorY E i)) hab
    have hm₂ := sum_range_add_sum_Ico (f:=fun i => (floorY E i - floorY E (i+1))) hab
    simp only [id, Nat.succ_eq_add_one] at h₁ h₂
    unfold climb descent
    omega
  · have h₁ : climb E b ≤ climb E a := sum_le_sum_of_subset (range_mono (by omega))
    have h₂ : descent E b ≤ descent E a := sum_le_sum_of_subset (range_mono (by omega))
    omega

lemma climb_mono (E : Finset Cell) : Monotone (climb E) :=
  fun _ _ h => sum_le_sum_of_subset (range_mono h)
lemma descent_mono (E : Finset Cell) : Monotone (descent E) :=
  fun _ _ h => sum_le_sum_of_subset (range_mono h)

lemma floorY_eq (E : Finset Cell) (x : ℕ) :
    (floorY E x : ℝ) = (floorY E 0 : ℝ) + climb E x - descent E x := by
  suffices floorY E x + descent E x = floorY E 0 + climb E x from by
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast this.symm) |>.symm
  induction x with
  | zero => simp [climb, descent]
  | succ x ih =>
    unfold climb descent at *
    rw [sum_range_succ, sum_range_succ]
    omega

end Debye.Cross
