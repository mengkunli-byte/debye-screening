import DBRatioRails
/-! Protection radius with two kinds of barriers: the physical square
and slit coordinates, which may be redundant or intersect. -/

open Finset Real
noncomputable section
namespace Debye.Slits
open Grid Onsager Shell
variable {n k : ℕ} {q : ℝ}

variable (L : Finset (Fin n)) (x : Fin k → Site n)

def breaks (i : Fin k) : Finset ℕ :=
  insert (near x i)
    (L.image (fun j => Nat.dist j.val (x i).1.val) ∪
      L.image (fun j => Nat.dist j.val (x i).2.val))

lemma breaks_ne (i : Fin k) : (breaks L x i).Nonempty := ⟨near x i,mem_insert_self _ _⟩

def guardDist (i : Fin k) := (breaks L x i).min' (breaks_ne L x i)

def rad (i : Fin k) := max 1 ((guardDist L x i + 1)/8)

lemma rad_pos (i : Fin k) : 0 < rad L x i := Nat.lt_of_lt_of_le zero_lt_one (le_max_left _ _)

lemma guard_near (i : Fin k) : guardDist L x i ≤ near x i :=
  min'_le _ _ (mem_insert_self _ _)

lemma rad_safe (i : Fin k) : rad L x i ≤ safe x i := by
  have := guard_near L x i
  unfold rad safe
  omega

lemma rad_le (i : Fin k) : rad L x i ≤ n := by
  have h := (guard_near L x i).trans (near_wall x i)
  rw [edgeDist_eq] at h
  have := (x i).1.isLt
  unfold rad
  omega

lemma guard_cap (i : Fin k) : guardDist L x i + 1 ≤ 16 * rad L x i := by
  unfold rad;omega

lemma rad_support (i : Fin k) {y : Site n}
    (hy : trial (rad L x i) (x i) y ≠ 0) :
    trial (safe x i) (x i) y ≠ 0 := by
  have hr := rad_pos L x i
  have he : trial (rad L x i) (x i) y ≤ trial (safe x i) (x i) y :=
    max_le_max le_rfl (sub_le_sub (log_le_log (by positivity)
      (show (rad L x i:ℝ) ≤ safe x i by exact_mod_cast rad_safe L x i)) le_rfl)
  exact ((trial_nonneg _ _ _).lt_of_ne' hy).trans_le he |>.ne'

lemma vanishes (i : Fin k) {y : Site n} (hy : y.1 ∈ L ∨ y.2 ∈ L) :
    trial (rad L x i) (x i) y = 0 := by
  have hu : guardDist L x i ≤ radius (x i) y := by
    rw [rad_symm]
    rcases hy with h|h
    · apply le_trans _ (le_max_left _ _)
      exact min'_le _ _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ h)))
    apply le_trans _ (le_max_right _ _)
    exact min'_le _ _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ h)))
  by_cases hr : rad L x i = 1
  · rw [hr,one_zero]
  exact trial_zero (rad_pos L x i) (by unfold rad at hr ⊢;omega)

lemma guard_charge (hq : 0 ≤ q) (i : Fin k) :
    unitPower q n (guardDist L x i) ≤ ∑ j,arrow (rims L q) (kernel q) x i j := by
  have hh : rims L q (x i) ≤ ∑ j,arrow (rims L q) (kernel q) x i j := by
    have hn := single_le_sum (s:=univ) (f:=arrow (rims L q) (kernel q) x i)
      (fun j _ => by
        unfold arrow; split
        · exact zero_le_one.trans ((wall_ge _ _).trans (walls_le _ _ _))
        exact kernel_nonneg _ _ _) (mem_univ i)
    simpa [arrow] using hn
  have hx : guardDist L x i ∈ breaks L x i := min'_mem _ _
  rcases mem_insert.mp hx with h|h
  · rw [h]
    apply (row_charge hq x i).trans
    apply sum_le_sum
    intro j _
    unfold arrow
    split
    · exact walls_le _ _ _
    exact le_rfl
  apply le_trans _ hh
  rcases mem_union.mp h with h|h
  · obtain ⟨j,hj,he⟩ := mem_image.mp h
    rw [←he]
    apply le_add_of_le_of_nonneg _ (rail_nn _ _ _)
    apply le_add_of_nonneg_of_le (side_nonneg _ _)
    exact single_le_sum (f:=fun j : Fin n => axis q j.val (x i).1)
      (fun _ _ => axis_nonneg _ _ _) hj
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  rw [←he]
  apply le_add_of_nonneg_of_le (rail_nn _ _ _)
  apply le_add_of_nonneg_of_le (side_nonneg _ _)
  exact single_le_sum (f:=fun j : Fin n => axis q j.val (x i).2)
    (fun _ _ => axis_nonneg _ _ _) hj

end Debye.Slits
