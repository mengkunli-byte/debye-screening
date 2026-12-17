import DBFinePath

/-!
# Connected supports force a coarse path of nonzero flags

The path is stopped in the eligible interior. This step makes explicit
why comparison at the outer wall of the original domain is not needed.
-/
noncomputable section
open Finset
namespace Debye.Cross
open RealBox

lemma Walk.stop {w : ℕ → Cell} {l : ℕ} (hw : Walk w l) {T : ℝ}
    (hT : 0 < T) (hend : T ≤ dist (w 0) (w l)) :
    ∃ j ≤ l, T ≤ dist (w 0) (w j) ∧ ∀ i ≤ j, dist (w 0) (w i) ≤ T+1 := by
  classical
  have ex : ∃ j, j ≤ l ∧ T ≤ dist (w 0) (w j) := ⟨_,le_rfl,hend⟩
  let j := Nat.find ex
  have hj : j ≤ l ∧ T ≤ dist (w 0) (w j) := Nat.find_spec ex
  have hp : 0 < j := by
    by_contra! h
    have h0 := hj.2
    simp only [Nat.eq_zero_of_le_zero h,dist,sub_self,abs_zero,max_self] at h0
    linarith
  have ht (i : ℕ) (hi : i < j) : dist (w 0) (w i) < T := by
    by_contra! hh
    exact Nat.find_min ex hi ⟨by omega,hh⟩
  refine ⟨j,hj.1,hj.2,?_⟩
  intro i hi
  rcases eq_or_lt_of_le hi with h|hh
  · subst i
    exact (dist_adj (hw.near (i:=j-1) (j:=j) (by omega) hj.1 (by omega) (by omega)) (w 0)).trans
      (add_le_add (ht _ (by omega)).le le_rfl)
  · linarith [ht i hh]

variable {d R n : ℕ} {o x : Cell} {S : Finset (Grid.Site d × Grid.Site d)}
  {w : ℕ → Grid.Site d} {l : ℕ} {D : ℝ} {E : Finset Cell} {k : Cell → ℤ}
  {a b : Grid.Site d → ℝ}

/-- Input geometry of patches. All starting sites lie in one coarse
cell, the endpoint support is far away, and the radius-D surround of
the starting patch still lies in the square where comparisons are legal. -/
structure Protected (o : Cell) (R n : ℕ) (x : Cell) (D : ℝ) (a b : Grid.Site d → ℝ) :
    Prop where
  size : 0 < R
  large : 3 ≤ D
  start : ∀ i, a i ≠ 0 → cellAt o R (lattice i) = x
  ends : ∀ i j, a i ≠ 0 → b j ≠ 0 → (D+1)*R ≤ dist (lattice i) (lattice j)
  domain : ∀ i j : Grid.Site d, a i ≠ 0 → dist (lattice i) (lattice j) ≤ (D+1)*R+1 →
    interior o R n (lattice j)

def Trigger (o : Cell) (R n : ℕ) (E : Finset Cell) (k : Cell → ℤ)
    (S : Finset (Grid.Site d × Grid.Site d)) :=
  ∀ u, InBox n u → k u = 0 → LocalLong o R u S → u ∈ E

theorem Protected.passage (h : Protected o R n x D a b)
    (hS : S ⊆ Grid.bonds d) (hc : connected a b S) (ht : Trigger o R n E k S) :
    Passage n E k x D := by
  obtain ⟨w,l,ha,hw,hb⟩ := (connected_iff_chain a b S).mp hc
  have h₀ := h.size
  have h₁ := h.large
  have hw' := chain_stars hS hw
  have hd := h.ends _ _ ha hb
  have hpos : 0 < (D+1)*R := mul_pos (by linarith) (by positivity)
  obtain ⟨j,hj,hh,hb'⟩ := hw'.stop hpos hd
  have hu (i : ℕ) (hi : i ≤ j) := h.domain _ _ ha (hb' i hi)
  refine ⟨fun i => cellAt o R (lattice (w i)),j,h.start _ ha,?_,?_,
     fun i hi => (hu i hi).2.2,?_⟩
  · rw [← h.start _ ha]
    have hf := hh.trans (cell_gap h₀ (hu 0 (by omega)) (hu j le_rfl))
    exact le_of_add_le_add_right ((mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<R)).mp hf)
  · exact fun i hi => (chain_walk hS hw i (hi.trans_le hj)).coarse_step h₀ o
  · intro i hi
    have hl := chain_forces_local hS hw h₀
      ((mul_le_mul_of_nonneg_right (show 4 ≤ D+1 by linarith)
        (Nat.cast_nonneg (α:=ℝ) R)).trans hd) (hi.trans hj) (hu i hi)
    let u := cellAt o R (lattice (w i))
    have hf : u ∈ E ∨ k u ≠ 0 :=
      or_iff_not_imp_right.mpr fun hk => ht _ (hu i hi).2.2 (not_not.mp hk) hl
    exact ite_eq_left hf

end Debye.Cross
