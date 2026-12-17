import DBOnEnergy

/-! The non-overlapping protection radius and its charging to one of the
Onsager arrows, with the same index convention for meshes and circles. -/
open Finset Real
noncomputable section
namespace Debye.Shell
open Grid Onsager
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

def edgeDist (x : Site n) :=
  min (min (Nat.dist 0 x.1.val) (Nat.dist (n-1) x.1.val))
      (min (Nat.dist 0 x.2.val) (Nat.dist (n-1) x.2.val))

def gapIndex (x : I → Site n) (i j : I) :=
  if j = i then edgeDist (x i) else radius (x i) (x j)

def minIndex (x : I → Site n) (i : I) :=
  (exists_min_image univ (gapIndex x i) (univ_nonempty_iff.mpr ⟨i⟩)).choose

def near (x : I → Site n) (i : I) := gapIndex x i (minIndex x i)

def safe (x : I → Site n) (i : I) := max 1 ((near x i + 1)/8)

lemma safe_pos (x : I → Site n) (i : I) : 0 < safe x i := Nat.lt_of_lt_of_le
  zero_lt_one (le_max_left _ _)

lemma near_le (x : I → Site n) (i j : I) : near x i ≤ gapIndex x i j :=
  (exists_min_image univ (gapIndex x i) (univ_nonempty_iff.mpr ⟨i⟩)).choose_spec.2 j
    (mem_univ _)

lemma near_wall (x : I → Site n) (i : I) : near x i ≤ edgeDist (x i) := by
  simpa [gapIndex] using near_le x i i

lemma near_pair (x : I → Site n) {i j : I} (h : i ≠ j) :
    near x i ≤ radius (x i) (x j) := by
  simpa [gapIndex,h.symm] using near_le x i j

lemma near_safe (x : I → Site n) (i : I) : near x i + 1 ≤ 16 * safe x i := by
  unfold safe; omega

lemma safe_small {x : I → Site n} {i : I} (h : 1 < safe x i) :
    8 * safe x i ≤ near x i + 1 := by
  unfold safe at h ⊢; omega

lemma one_zero (x y : Site n) : trial 1 x y = 0 := by
  have hh : 1 ≤ radiusSq (xgap x y) (ygap x y) := le_max_left _ _
  rw [trial,Nat.cast_one,log_one,max_eq_left]
  linarith [log_nonneg hh]

lemma nonzero_trial {x : I → Site n} {i : I} {y : Site n}
    (h : trial (safe x i) (x i) y ≠ 0) : 1 < safe x i ∧ radius (x i) y < safe x i := by
  refine ⟨?_,trial_lt (safe_pos _ _) h⟩
  by_contra! hs
  rw [show safe x i = 1 from le_antisymm hs (safe_pos x i), one_zero] at h
  exact h rfl

lemma edgeDist_eq (x : Site n) : edgeDist x =
    min (min x.1.val (n-1-x.1.val)) (min x.2.val (n-1-x.2.val)) := by
  unfold edgeDist Nat.dist; omega

lemma triangle (x y z : Site n) : radius x z ≤ radius x y + radius y z := by
  apply max_le
  · exact (Nat.dist.triangle_inequality _ y.1.val _).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (Nat.dist.triangle_inequality _ y.2.val _).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

lemma separated (x : I → Site n) {i j : I} {y z : Site n} (h : i ≠ j)
    (hy : trial (safe x i) (x i) y ≠ 0) (hz : trial (safe x j) (x j) z ≠ 0) :
    1 < radius y z := by
  obtain ⟨hi,hi'⟩ := nonzero_trial hy
  obtain ⟨hj,hj'⟩ := nonzero_trial hz
  have h1 := safe_small hi
  have h2 := safe_small hj
  have hr := near_pair x h
  have hr' := near_pair x h.symm
  rw [rad_symm (x j)] at hr'
  rw [rad_symm (x j)] at hj'
  have hl := triangle (x i) y (x j)
  have hs := triangle y z (x j)
  omega

lemma no_offdiag (x : I → Site n) {i j : I} (h : i ≠ j) :
    trial (safe x i) (x i) (x j) = 0 := by
  by_contra hn
  obtain ⟨hi,hi'⟩ := nonzero_trial hn
  have h1 := safe_small hi
  have hr := near_pair x h
  omega

lemma on_wall (x : I → Site n) (i : I) {y : Site n} (hy : groundedEnds y ≠ 0) :
    trial (safe x i) (x i) y = 0 := by
  by_contra hn
  obtain ⟨hi,hi'⟩ := nonzero_trial hn
  have h1 := safe_small hi
  have hr := near_wall x i
  have he : edgeDist (x i) ≤ radius (x i) y := by
    unfold groundedEnds at hy
    rw [edgeDist_eq]
    unfold radius xgap ygap Nat.dist
    split_ifs at hy <;> omega
  omega

lemma decrease {q : ℝ} (hq : 0 ≤ q) {n u v : ℕ} (h : u ≤ v) :
    unitPower q n v ≤ unitPower q n u := by
  unfold unitPower
  apply Real.rpow_le_rpow (by positivity) _ hq
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

lemma wall_charge {q : ℝ} (x : Fin n) :
    unitPower q n (min (Nat.dist 0 x.val) (Nat.dist (n-1) x.val)) ≤ Onsager.side q x := by
  have hl := axis_nonneg q 0 x
  have hr := axis_nonneg q (n-1) x
  unfold Onsager.side
  rcases le_total (Nat.dist 0 x.val) (Nat.dist (n-1) x.val) with h|h
  · rw [min_eq_left h]
    change axis q 0 x ≤ _
    linarith
  · rw [min_eq_right h]
    change axis q (n-1) x ≤ _
    linarith

omit [Fintype I] in
lemma charge {q : ℝ} (hq : 0 ≤ q) (x : I → Site n) (i j : I) :
    unitPower q n (gapIndex x i j) ≤ arrow (walls q) (kernel q) x i j := by
  unfold gapIndex arrow
  split_ifs with h
  · rw [edgeDist,walls]
    rcases le_total (min (Nat.dist 0 (x i).1.val) (Nat.dist (n-1) (x i).1.val))
      (min (Nat.dist 0 (x i).2.val) (Nat.dist (n-1) (x i).2.val)) with he|he
    · rw [min_eq_left he]
      exact (wall_charge _).trans (le_add_of_nonneg_right (side_nonneg _ _))
    · rw [min_eq_right he]
      exact (wall_charge _).trans (le_add_of_nonneg_left (side_nonneg _ _))
  · exact le_min (decrease hq (le_max_left _ _)) (decrease hq (le_max_right _ _))

lemma row_charge {q : ℝ} (hq : 0 ≤ q) (x : I → Site n) (i : I) :
    unitPower q n (near x i) ≤ ∑ j, arrow (walls q) (kernel q) x i j := by
  apply (charge hq x i (minIndex x i)).trans
  apply single_le_sum _ (mem_univ _)
  intro j _
  unfold arrow
  split
  · exact zero_le_one.trans (wall_ge _ _)
  · exact kernel_nonneg _ _ _
end Debye.Shell
