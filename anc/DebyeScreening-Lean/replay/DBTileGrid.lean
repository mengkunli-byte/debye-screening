import DBSiteTail

/-! Exact rectangular tiling on the mesh. Intervals are half-open in
integer coordinates; the collar only sees the ambient lattice. -/
noncomputable section
open Finset
namespace Debye.Cross
open RealBox

variable {d n R : ℕ} {o u : Cell}

def gridTiles (d : ℕ) (o : Cell) (R : ℕ) (u : Cell) : Finset (Grid.Site d) :=
  univ.filter fun i =>
    o.1+u.1*R ≤ i.1.val ∧ i.1.val < o.1+u.1*R+R ∧
    o.2+u.2*R ≤ i.2.val ∧ i.2.val < o.2+u.2*R+R

lemma tile_mem {i : Grid.Site d} :
    i ∈ gridTiles d o R u ↔
    o.1+u.1*R ≤ i.1.val ∧ i.1.val < o.1+u.1*R+R ∧
    o.2+u.2*R ≤ i.2.val ∧ i.2.val < o.2+u.2*R+R := by simp [gridTiles]

lemma axis_eq (hR : 0 < R) {r i x : ℕ} (h₁ : r+i*R ≤ x) (h₂ : x < r+i*R+R) :
    axis r R x = i := by
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hR).mpr
      (by rw [Nat.succ_mul]; omega))
  · exact (Nat.le_div_iff_mul_le hR).mpr (by omega)

lemma tile_at (hR : 0 < R) {i : Grid.Site d} (hi : i ∈ gridTiles d o R u) :
    cellAt o R (lattice i) = u := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := tile_mem.mp hi
  exact Prod.ext (axis_eq hR h₁ h₂) (axis_eq hR h₃ h₄)

lemma tile_in {v : Cell} {i : Grid.Site d} (hi : i ∈ gridTiles d o R u) (ha : Adj v u) :
    collar o R v (lattice i) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := tile_mem.mp hi
  obtain ⟨h₅,h₆,h₇,h₈⟩ := ha
  have hu {a b : ℕ} (h : a ≤ b+1) : a*R ≤ b*R+R := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right R h
  unfold collar lattice
  dsimp
  have := hu h₅
  have := hu h₆
  have := hu h₇
  have := hu h₈
  omega

lemma tile_count (hu : u ∈ square n) (hx : o.1+n*R+R ≤ d) (hy : o.2+n*R+R ≤ d) :
    (gridTiles d o R u).card = R^2 := by
  obtain ⟨hu,hv⟩ := (square_mem n u).mp hu
  have mx := Nat.mul_le_mul_right R hu
  have my := Nat.mul_le_mul_right R hv
  let f : Grid.Site d → Cell := fun i =>
    (i.1.val-(o.1+u.1*R),i.2.val-(o.2+u.2*R))
  rw [show R^2 = ((range R) ×ˢ (range R)).card by simp [sq]]
  refine card_bij (fun i _ => f i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := tile_mem.mp hi
    simp only [f,mem_product,mem_range]
    omega
  · intro i hi j hj he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := tile_mem.mp hi
    obtain ⟨h₅,h₆,h₇,h₈⟩ := tile_mem.mp hj
    simp only [f,Prod.mk.injEq] at he
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rintro ⟨x,y⟩ h
    simp only [mem_product,mem_range] at h
    refine ⟨(⟨o.1+u.1*R+x,by omega⟩,⟨o.2+u.2*R+y,by omega⟩), ?_, ?_⟩
    · rw [tile_mem]; dsimp; omega
    · simp [f]

lemma tile_grid (hR : 0 < R) (hx : o.1+n*R+R ≤ d) (hy : o.2+n*R+R ≤ d) :
    Tile n (R^2) (gridTiles d o R) := by
  refine ⟨by positivity,fun _ hu => tile_count hu hx hy,?_⟩
  intro u _ v _ hne
  exact disjoint_left.mpr fun _ hu hv => hne ((tile_at hR hu).symm.trans (tile_at hR hv))

lemma in_outer {i : Grid.Site d} (hR : 0 < R)
    (hx : o.1 ≤ i.1.val ∧ i.1.val < o.1+n*R+R)
    (hy : o.2 ≤ i.2.val ∧ i.2.val < o.2+n*R+R) :
    interior o R n (lattice i) := by
  exact ⟨hx.1,hy.1,Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hR).mpr
    (by simp only [Nat.succ_mul]; omega)),Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hR).mpr
      (by simp only [Nat.succ_mul]; omega))⟩

end Debye.Cross
