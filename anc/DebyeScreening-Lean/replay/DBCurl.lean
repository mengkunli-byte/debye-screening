import DBAnimal

/-!
# Integer plateaux by splitting exact discrete gradients, not Jordan curves

Let z vanish precisely on the good, correctly labelled sites. Each jump
edge has a bad endpoint. Split its differential according to the star
component of that endpoint. Every plaquette's four vertices are pairwise
star adjacent, so each part still has zero curl. Integration from a
column outside the component produces a potential supported on its
coordinate hull. We work over ℝ here; reduction modulo two is unnecessary.
-/
noncomputable section
open Finset
namespace Debye.Cross

def InBox (n : ℕ) (u : Cell) := u.1 ≤ n ∧ u.2 ≤ n

inductive Edge : Cell → Cell → Prop
| right (i j : ℕ) : Edge (i,j) (i+1,j)
| above (i j : ℕ) : Edge (i,j) (i,j+1)
| symm {x y : Cell} : Edge x y → Edge y x

lemma Edge.adj {x y : Cell} (h : Edge x y) : Adj x y := by
  induction h with
  | right | above => simp [Adj]; omega
  | symm _ ih => exact ih.sym

def Stable (n : ℕ) (B : Finset Cell) (z : Cell → ℝ) :=
  ∀ u v, InBox n u → InBox n v → Edge u v → u ∉ B → v ∉ B → z v = z u

def diff (z : Cell → ℝ) (C : Finset Cell) (u v : Cell) :=
  if u ∈ C ∨ v ∈ C then z v-z u else 0

def dx (z : Cell → ℝ) (C : Finset Cell) (i j : ℕ) := diff z C (i,j) (i+1,j)
def dy (z : Cell → ℝ) (C : Finset Cell) (i j : ℕ) := diff z C (i,j) (i,j+1)

variable {n : ℕ} {B C : Finset Cell} {z : Cell → ℝ}

lemma Stable.capture (h : Stable n B z) (hc : C ∈ components B)
    {w : Cell} (hw : w ∈ C) {u v : Cell}
    (hu : InBox n u) (hv : InBox n v) (he : Edge u v) (hu' : Adj w u) (hv' : Adj w v) :
    diff z C u v = z v-z u := by
  unfold diff
  split
  · rfl
  · next hh =>
    have hm := h u v hu hv he
      (fun ha => hh (Or.inl (comp_step hc hw ha hu')))
      (fun ha => hh (Or.inr (comp_step hc hw ha hv')))
    simp [hm]

lemma Stable.plaquette (h : Stable n B z) (hc : C ∈ components B)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    dx z C i j + dy z C (i+1) j = dy z C i j + dx z C i (j+1) := by
  by_cases ht : ∃ w ∈ C, (w=(i,j) ∨ w=(i+1,j) ∨ w=(i,j+1) ∨ w=(i+1,j+1))
  · obtain ⟨w,hw,hv⟩ := ht
    have ha : Adj w (i,j) ∧ Adj w (i+1,j) ∧ Adj w (i,j+1) ∧ Adj w (i+1,j+1) := by
      rcases hv with rfl|rfl|rfl|rfl <;> simp [Adj] <;> omega
    have h1 : InBox n (i,j) := ⟨hi.le,hj.le⟩
    have h2 : InBox n (i+1,j) := ⟨hi,hj.le⟩
    have h3 : InBox n (i,j+1) := ⟨hi.le,hj⟩
    have h4 : InBox n (i+1,j+1) := ⟨hi,hj⟩
    unfold dx dy
    rw [h.capture hc hw h1 h2 (.right i j) ha.1 ha.2.1,
        h.capture hc hw h2 h4 (.above (i+1) j) ha.2.1 ha.2.2.2,
        h.capture hc hw h1 h3 (.above i j) ha.1 ha.2.2.1,
        h.capture hc hw h3 h4 (.right i (j+1)) ha.2.2.1 ha.2.2.2]
    ring
  · have h1 : (i,j) ∉ C := fun hm => ht ⟨_,hm,Or.inl rfl⟩
    have h2 : (i+1,j) ∉ C := fun hm => ht ⟨_,hm,Or.inr (Or.inl rfl)⟩
    have h3 : (i,j+1) ∉ C := fun hm => ht ⟨_,hm,Or.inr (Or.inr (Or.inl rfl))⟩
    have h4 : (i+1,j+1) ∉ C := fun hm => ht ⟨_,hm,Or.inr (Or.inr (Or.inr rfl))⟩
    simp [dx,dy,diff,h1,h2,h3,h4]

def row (z : Cell → ℝ) (C : Finset Cell) (i j : ℕ) := ∑ a ∈ range i, dx z C a j
def potential (z : Cell → ℝ) (C : Finset Cell) (a : ℕ) (u : Cell) :=
  row z C u.1 u.2 - row z C a u.2

lemma row_shift (z : Cell → ℝ) (C : Finset Cell) (i j : ℕ) :
    row z C (i+1) j = row z C i j + dx z C i j := sum_range_succ _ _

lemma Stable.row_inc (h : Stable n B z) (hc : C ∈ components B)
    {i j : ℕ} (hi : i ≤ n) (hj : j < n) :
    row z C i (j+1) - row z C i j = dy z C i j - dy z C 0 j := by
  induction i with
  | zero => simp [row]
  | succ i ih =>
    rw [row_shift,row_shift]
    linarith [ih (by omega), h.plaquette hc hi hj]

lemma dy_zero {i : ℕ} (hi : i ∉ C.image Prod.fst) (z : Cell → ℝ) (j : ℕ) :
    dy z C i j = 0 := by
  have hh (b : ℕ) : (i,b) ∉ C := fun hm => hi (mem_image_of_mem Prod.fst hm)
  simp [dy,diff,hh]

lemma row_zero {j : ℕ} (hj : j ∉ C.image Prod.snd) (z : Cell → ℝ) (i : ℕ) :
    row z C i j = 0 := by
  have hh (b : ℕ) : (b,j) ∉ C := fun hm => hj (mem_image_of_mem Prod.snd hm)
  simp [row,dx,diff,hh]

lemma Stable.gradient (h : Stable n B z) (hc : C ∈ components B)
    {a : ℕ} (ha : a ≤ n) (ha' : a ∉ C.image Prod.fst)
    {u v : Cell} (he : Edge u v) (hu : InBox n u) (hv : InBox n v) :
    potential z C a v - potential z C a u = diff z C u v := by
  induction he with
  | right i j =>
    change row z C (i+1) j - row z C a j - (row z C i j - row z C a j) = dx z C i j
    rw [row_shift]; ring
  | above i j =>
    change row z C i (j+1) - row z C a (j+1) - (row z C i j - row z C a j) = dy z C i j
    have h₁ := h.row_inc hc hu.1 (show j < n from hv.2)
    have h₂ := h.row_inc hc ha (show j < n from hv.2)
    rw [dy_zero ha'] at h₂
    change row z C i (j+1) - row z C i j = _ at h₁
    linarith
  | @symm x y _ ih =>
    have hrev : diff z C y x = -diff z C x y := by
      simp only [diff, or_comm (a:=y ∈ C) (b:=x ∈ C)]
      split <;> ring
    rw [hrev, ← ih hv hu]; ring

lemma Stable.vanish (h : Stable n B z) (hc : C ∈ components B)
    {a b : ℕ} (ha : a ≤ n) (ha' : a ∉ C.image Prod.fst)
    (hb : b ≤ n) (hb' : b ∉ C.image Prod.snd)
    {u : Cell} (hu : InBox n u) (hu' : u ∉ hull C) : potential z C a u = 0 := by
  obtain ⟨i,j⟩ := u
  change i ≤ n ∧ j ≤ n at hu
  by_cases hy : j ∈ C.image Prod.snd
  · have hx : i ∉ C.image Prod.fst := fun hx => hu' (mem_product.mpr ⟨hx,hy⟩)
    have hconst (t : ℕ) (ht : t ≤ n) :
        potential z C a (i,t) = potential z C a (i,0) := by
      induction t with
      | zero => rfl
      | succ t ih =>
        have hd := h.gradient hc ha ha' (.above i t) ⟨hu.1,by change t ≤ n; omega⟩ ⟨hu.1,ht⟩
        change _ = dy z C i t at hd
        rw [dy_zero hx] at hd
        exact (sub_eq_zero.mp hd).trans (ih (by omega))
    rw [hconst j hu.2, ← hconst b hb]
    simp [potential,row_zero hb']
  · simp [potential,row_zero hy]

lemma missing {D : Finset Cell} (hD : D.card ≤ n) (f : Cell → ℕ) :
    ∃ a ≤ n, a ∉ D.image f := by
  by_contra! hn
  have hs : range (n+1) ⊆ D.image f := fun a ha => hn a (Nat.le_of_lt_succ (mem_range.mp ha))
  have hh := (card_le_card hs).trans card_image_le
  rw [card_range] at hh
  omega


lemma Stable.recombine (h : Stable n B z) {u v : Cell} (hu : InBox n u) (hv : InBox n v)
    (he : Edge u v) : ∑ C ∈ components B, diff z C u v = z v - z u := by
  by_cases hz : z v = z u
  · simp [diff, hz]
  have hx : u ∈ B ∨ v ∈ B := by
    by_contra! hc
    exact hz (h _ _ hu hv he hc.1 hc.2)
  have hC : ∃ C ∈ components B, u ∈ C ∨ v ∈ C := by
    rcases hx with hx|hx
    · exact ⟨component B u,mem_image_of_mem _ hx,Or.inl (rooted hx)⟩
    · exact ⟨component B v,mem_image_of_mem _ hx,Or.inr (rooted hx)⟩
  obtain ⟨C,hc,hc'⟩ := hC
  rw [sum_eq_single_of_mem C hc]
  · simp [diff,hc']
  · intro D hd hne
    have hno : ¬(u ∈ D ∨ v ∈ D) := by
      intro hm
      have hdis := disjoint_left.mp (comp_disjoint hd hc hne)
      rcases hc' with hx|hx <;> rcases hm with hy|hy
      · exact hdis hy hx
      · exact hdis hy (comp_step hc hx (comp_sub hd hy) he.adj)
      · exact hdis hy (comp_step hc hx (comp_sub hd hy) he.adj.sym)
      · exact hdis hy hx
    simp [diff,hno]

lemma constant_on_box {F : Cell → ℝ}
    (h : ∀ u v, InBox n u → InBox n v → Edge u v → F v = F u) :
    ∀ u, InBox n u → F u = F (0,0) := by
  rintro ⟨i,j⟩ ⟨hi,hj⟩
  change i ≤ n at hi
  change j ≤ n at hj
  have hrow : F (i,j) = F (0,j) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (h _ _ ⟨show i ≤ n by omega,hj⟩ ⟨hi,hj⟩ (.right i j)).trans (ih (by omega))
  rw [hrow]
  clear hrow
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (h _ _ ⟨Nat.zero_le _,show j ≤ n by omega⟩ ⟨Nat.zero_le _,hj⟩
      (.above 0 j)).trans (ih (by omega))

/-- There is an exact decomposition into one constant and local defects. -/
theorem Stable.split (h : Stable n B z) (hs : ∀ C ∈ components B, C.card ≤ n) :
    ∃ m : ℝ, ∃ F : Finset Cell → Cell → ℝ,
      (∀ u, InBox n u → z u = m + ∑ C ∈ components B, F C u) ∧
      (∀ C ∈ components B, ∀ u, InBox n u → u ∉ hull C → F C u = 0) ∧
      (∀ C ∈ components B, ∀ u v, InBox n u → InBox n v → Edge u v →
        z u = z v → F C u = F C v) := by
  choose! a ha ha' using fun C hc => missing (hs C hc) Prod.fst
  let F := fun C => potential z C (a C)
  let d := fun u => z u - ∑ C ∈ components B, F C u
  have hd : ∀ u v, InBox n u → InBox n v → Edge u v → d v = d u := by
    intro u v hu hv he
    have hsum : (∑ C ∈ components B, F C v) - (∑ C ∈ components B, F C u) = z v-z u := by
      rw [← sum_sub_distrib, ← h.recombine hu hv he]
      exact sum_congr rfl fun C hc => h.gradient hc (ha C hc) (ha' C hc) he hu hv
    unfold d
    linarith
  refine ⟨d (0,0), F, ?_, ?_, ?_⟩
  · intro u hu
    exact sub_eq_iff_eq_add.mp (constant_on_box hd u hu)
  · intro C hc u hu hnu
    obtain ⟨b,hb,hb'⟩ := missing (hs C hc) Prod.snd
    exact h.vanish hc (ha C hc) (ha' C hc) hb hb' hu hnu
  · intro C hc u v hu hv he hz
    have hh := h.gradient hc (ha C hc) (ha' C hc) he hu hv
    rw [show diff z C u v = 0 by simp [diff,hz]] at hh
    exact (sub_eq_zero.mp hh).symm

/-- A constant nonzero path belongs to one and the same component hull.
No minimal circuit, exterior boundary or disjointness of hulls is used. -/
theorem Stable.confined (h : Stable n B z) (hs : ∀ C ∈ components B, C.card ≤ n)
    (h0 : ∃ u, InBox n u ∧ z u = 0 ∧ ∀ C ∈ components B, u ∉ hull C)
    {w : ℕ → Cell} {k : ℕ}
    (hw : ∀ i < k, w i = w (i+1) ∨ Edge (w i) (w (i+1)))
    (ht : ∀ i ≤ k, InBox n (w i))
    (hz : ∀ i ≤ k, z (w i) = 1) :
    ∃ C ∈ components B, ∀ i ≤ k, w i ∈ hull C := by
  obtain ⟨m,F,hF,hv,he⟩ := h.split hs
  obtain ⟨u,hu,hzu,hn⟩ := h0
  have hm := hF u hu
  rw [hzu, sum_eq_zero (fun C hc => hv C hc u hu (hn C hc)),add_zero] at hm
  have hw0 := hF (w 0) (ht 0 (Nat.zero_le _))
  rw [hz 0 (Nat.zero_le _),← hm,zero_add] at hw0
  obtain ⟨C,hc,hC⟩ : ∃ C ∈ components B, F C (w 0) ≠ 0 := by
    by_contra! hn'
    rw [sum_eq_zero hn'] at hw0
    exact one_ne_zero hw0
  have hconst (i : ℕ) (hi : i ≤ k) : F C (w i) = F C (w 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i ≤ k := by omega
      rcases hw i hi with hh|hh
      · rw [← hh]
        exact ih hi'
      · exact (he C hc _ _ (ht i hi') (ht _ hi) hh ((hz _ hi').trans (hz _ hi).symm)).symm.trans
          (ih hi')
  exact ⟨C,hc, fun i hi => by
    by_contra hn'
    exact hC ((hconst i hi).symm.trans (hv C hc _ (ht i hi) hn'))⟩

end Debye.Cross
