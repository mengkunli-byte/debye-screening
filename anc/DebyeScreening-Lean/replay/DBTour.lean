import DBAnimal

/-!
# Counting rooted star animals without a lattice topology assumption

A connected set of size l has a walk of length 2l from any prescribed
root whose range is precisely that set. The ninth symbol means "stay".
-/
noncomputable section
open Finset
namespace Debye.Cross

def near (x : Cell) := Icc (x.1-1) (x.1+1) ×ˢ Icc (x.2-1) (x.2+1)

lemma mem_near {x y : Cell} (h : Adj x y) : y ∈ near x := by
  unfold Adj at h
  simp only [near,mem_product,mem_Icc]
  omega

lemma near_size (x : Cell) : (near x).card ≤ 9 := by
  rw [near,card_product,Nat.card_Icc,Nat.card_Icc]
  rw [show (9 : ℕ) = 3*3 by rfl]
  apply Nat.mul_le_mul <;> omega

abbrev State := Cell × Finset Cell

def follow (s : State) : Finset State :=
  (near s.1).image fun x => (x, insert x s.2)

def explored (x : Cell) : ℕ → Finset State
  | 0 => {(x,{x})}
  | j+1 => (explored x j).biUnion follow

lemma explored_card (x : Cell) (j : ℕ) : (explored x j).card ≤ 9^j := by
  induction j with
  | zero => simp [explored]
  | succ j ih =>
    rw [explored,pow_succ]
    calc
      _ ≤ ∑ s ∈ explored x j, (follow s).card := card_biUnion_le
      _ ≤ ∑ _s ∈ explored x j, 9 := sum_le_sum fun s _ =>
        card_image_le.trans (near_size s.1)
      _ = (explored x j).card*9 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ih

lemma Walk.explores {w : ℕ → Cell} {n : ℕ} (hw : Walk w n) :
    (w n, Active w n) ∈ explored (w 0) n := by
  induction n with
  | zero => simp [explored,Active]
  | succ n ih =>
    rw [explored]
    refine mem_biUnion.mpr ⟨_,ih (fun k hk => hw k (by omega)),?_⟩
    refine mem_image.mpr ⟨_,mem_near (hw n (by omega)),?_⟩
    simp only [Active,range_add_one,image_insert]

def detour (w : ℕ → Cell) (i : ℕ) (y : Cell) (j : ℕ) :=
  if j ≤ i then w j else if j = i+1 then y else w (j-2)

lemma Walk.detour {w : ℕ → Cell} {n i : ℕ} {y : Cell}
    (hw : Walk w n) (hi : i ≤ n) (hy : Adj (w i) y) :
    Walk (Cross.detour w i y) (n+2) := by
  intro j hj
  rcases lt_trichotomy j i with h|rfl|h
  · simp only [Cross.detour, h.le, show j+1 ≤ i from h, ↓reduceIte]
    exact hw _ (by omega)
  · simp [Cross.detour,hy]
  · by_cases hj' : j = i+1
    · subst j
      simpa [Cross.detour] using hy.sym
    · simp only [Cross.detour, hj', h.not_ge,
        show ¬j+1 ≤ i by omega, show ¬j+1 = i+1 by omega, ↓reduceIte]
      rw [show j+1-2 = j-2+1 by omega]
      exact hw _ (by omega)

lemma detour_active (w : ℕ → Cell) {i n : ℕ} (hi : i ≤ n) (y : Cell) :
    Active (detour w i y) (n+2) = insert y (Active w n) := by
  ext z
  simp only [Active,mem_insert,mem_image,mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    unfold detour
    split
    · exact Or.inr ⟨_,by omega,rfl⟩
    · split
      · exact Or.inl rfl
      · exact Or.inr ⟨_,by omega,rfl⟩
  · rintro (rfl|⟨j,hj,rfl⟩)
    · exact ⟨i+1,by omega,by simp [detour]⟩
    · by_cases h : j ≤ i
      · exact ⟨j,by omega,by simp [detour,h]⟩
      · exact ⟨j+2,by omega,by simp [detour,show ¬j+2 ≤ i by omega,
          show j+2 ≠ i+1 by omega]⟩

lemma Connected.grow {C : Finset Cell} (hc : Connected C)
    {x : Cell} (hx : x ∈ C) {k : ℕ} (hk : k+1 ≤ C.card) :
    ∃ w : ℕ → Cell, w 0 = x ∧ Walk w (2*(k+1)) ∧
      Active w (2*(k+1)) ⊆ C ∧ (Active w (2*(k+1))).card = k+1 := by
  induction k with
  | zero =>
    have h0 : Active (fun _ => x) (2*(0+1)) = {x} := by
      ext y
      simp only [Active,mem_image,mem_singleton]
      exact ⟨fun ⟨_,_,h⟩ => h.symm, fun h => ⟨0,mem_range.mpr (by decide),h.symm⟩⟩
    refine ⟨fun _ => x,rfl,?_,?_,?_⟩
    · exact fun _ _ => by simp [Adj]
    · simpa only [h0,singleton_subset_iff] using hx
    · rw [h0,card_singleton]
  | succ k ih =>
    obtain ⟨w,hw0,hw,hs,he⟩ := ih (by omega)
    let n := 2*(k+1)
    let E := Active w n
    have hlt : E.card < C.card := by change (Active w (2*(k+1))).card < _; omega
    have hn : ¬C ⊆ E := fun h => hlt.not_ge (card_le_card h)
    obtain ⟨z,hz,hz'⟩ := not_subset.mp hn
    have hxx : x ∈ E := mem_image.mpr ⟨0,mem_range.mpr (by omega),hw0⟩
    obtain ⟨u,_,y,hy,hu,hy',ha⟩ := hc (fun b => b ∈ E) x hx z hz hxx hz'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show 2*(k+1+1) = n+2 by omega]
    refine ⟨detour w i y,by simp [detour,hw0],hw.detour hi' ha,?_,?_⟩
    · rw [detour_active w hi']
      exact insert_subset hy hs
    · rw [detour_active w hi',card_insert_of_notMem hy',he]

lemma Connected.tour {C : Finset Cell} (hc : Connected C)
    {x : Cell} (hx : x ∈ C) :
    C ∈ (explored x (2*C.card)).image Prod.snd := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr ⟨x,hx⟩).ne'
  obtain ⟨w,hw0,hw,hs,he⟩ := hc.grow hx (k:=k) hk.ge
  rw [hk,← hw0]
  have hh := hw.explores
  exact mem_image.mpr ⟨_,hh,eq_of_subset_of_card_le hs (he.trans hk.symm).ge⟩

def rootedAnimals (x : Cell) (l : ℕ) := (explored x (2*l)).image Prod.snd

theorem rootedAnimals_bound (x : Cell) (l : ℕ) : (rootedAnimals x l).card ≤ 81^l := by
  calc
    _ ≤ (explored x (2*l)).card := card_image_le
    _ ≤ 9^(2*l) := explored_card x _
    _ = _ := by rw [pow_mul]; rfl

end Debye.Cross
