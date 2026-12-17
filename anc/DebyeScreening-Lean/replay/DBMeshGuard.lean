import DBPatchCover
import DBPatch

/-! Locating a coarse square with a macroscopic fixed margin on each
side of the physical mesh. The same number of coarse cells works along
the whole mesh refinement of a fixed physical vessel. -/
open Filter
noncomputable section
namespace Debye.Cross
open Grid

def depth (s : ℕ) (Q : Square) : ℕ := ⌊2*Q.radius/s⌋₊-60
def origin (R : ℕ) : Cell := (25*R,25*R)

structure Fit (s n : ℕ) (Q : Square) : Prop where
  scale : 0 < s
  pos : 0 < n
  lower : ((n:ℝ)+60)*s ≤ 2*Q.radius
  upper : 2*Q.radius < ((n:ℝ)+61)*s

variable {s n N d : ℕ} {Q : Square}

theorem deep (hs : 0 < s) : Tendsto (depth s) Square.exhaust atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [Square.large (((m:ℝ)+60)*s)] with q hq
  have hu : (((m+60:ℕ):ℝ)) ≤ 2*q.radius/s := by
    rw [le_div_iff₀ (by positivity)]
    push_cast
    unfold Square.clearance at hq
    linarith [q.pos,norm_nonneg q.center]
  unfold depth
  exact Nat.le_sub_of_add_le (Nat.le_floor hu)

theorem fit_eventual (hs : 0 < s) : ∀ᶠ Q in Square.exhaust, Fit s (depth s Q) Q := by
  filter_upwards [(deep hs).eventually (eventually_ge_atTop 1)] with Q hq
  have he : (depth s Q:ℝ)+60 = ⌊2*Q.radius/s⌋₊ := by
    exact_mod_cast (show depth s Q+60 = ⌊2*Q.radius/s⌋₊ from by unfold depth at *; omega)
  have hn : 0 < Q.radius := Q.pos
  refine ⟨hs,hq,?_,?_⟩
  · rw [he]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  · apply (div_lt_iff₀ (by positivity)).mp
    linarith [Nat.lt_floor_add_one (2*Q.radius/s)]

lemma Fit.room (h : Fit s n Q) (hN : 0 < N) :
    (origin (s*N)).1 + n*(s*N) + (s*N) + 25*(s*N) ≤ order Q N := by
  have hs := h.scale
  have hz : (1:ℝ) ≤ (s:ℝ)*N := by exact_mod_cast Nat.mul_pos hs hN
  have hp := Nat.lt_floor_add_one (Q.radius*N)
  unfold origin order
  dsimp
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  linarith only [hz,hp,mul_le_mul_of_nonneg_right h.lower (Nat.cast_nonneg (α:=ℝ) N)]

theorem Fit.tile (h : Fit s n Q) (hN : 0 < N) :
    Tile n ((s*N)^2) (gridTiles (order Q N) (origin (s*N)) (s*N)) := by
  have hr := le_trans (Nat.le_add_right _ _) (h.room hN)
  exact tile_grid (Nat.mul_pos h.scale hN) hr hr

lemma loc_one (a : ℝ) (r k : ℕ) :
    a+((k:ℝ)+1/2-((2*r+1:ℕ):ℝ)/2)*mesh N = a+((k:ℝ)-r)/N := by
  unfold mesh
  push_cast
  rw [div_eq_mul_inv]
  ring

lemma Fit.in_axis (h : Fit s n Q) (hN : 0 < N) {k : ℕ}
    (hk : |((k:ℝ) - ⌊Q.radius*N⌋₊)/N| ≤ Q.radius-45*s) :
    25*(s*N) ≤ k ∧ k < 25*(s*N)+n*(s*N)+s*N := by
  have hs := h.scale
  have hz : (1:ℝ) ≤ (s:ℝ)*N := by exact_mod_cast Nat.mul_pos hs hN
  have hp := Nat.lt_floor_add_one (Q.radius*N)
  have ht : (⌊Q.radius*N⌋₊:ℝ) ≤ Q.radius*N :=
    Nat.floor_le (mul_nonneg Q.pos.le (Nat.cast_nonneg N))
  obtain ⟨hl,hu⟩ := abs_le.mp hk
  have hi := (le_div_iff₀ (by positivity)).mp hl
  have hj := (div_le_iff₀ (by positivity)).mp hu
  constructor
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith
  · apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith only [hz,hj,ht,mul_lt_mul_of_pos_right h.upper (Nat.cast_pos (α:=ℝ) |>.mpr hN)]

lemma Fit.inside (h : Fit s n Q) (hN : 0 < N) {i : Site (order Q N)}
    (hi : ‖location Q.center (mesh N) i‖ ≤ Q.clearance-45*s) :
    interior (origin (s*N)) (s*N) n (lattice i) := by
  have h₀ : ‖location Q.center (mesh N) i - Q.center‖ ≤ Q.radius-45*s :=
    (norm_sub_le _ _).trans (by unfold Square.clearance at hi; linarith)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs] at h₀
  simp only [location,order,loc_one,add_sub_cancel_left,max_le_iff] at h₀
  exact in_outer (Nat.mul_pos h.scale hN) (h.in_axis hN h₀.1) (h.in_axis hN h₀.2)

lemma lattice_dist (hN : 0 < N) (z : Plane) (i j : Site d) :
    dist (lattice i) (lattice j) = ‖location z (mesh N) i - location z (mesh N) j‖ * N := by
  have he (c : ℝ) (x y : ℕ) :
      |(x:ℝ)-y| = |(c+(x+1/2-(d:ℝ)/2)*mesh N)-(c+(y+1/2-(d:ℝ)/2)*mesh N)| * N := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),← abs_mul]
    congr 1
    unfold mesh
    field_simp
    ring
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs,
    max_mul_of_nonneg _ _ (Nat.cast_nonneg N)]
  exact congrArg₂ max (he z.1 _ _) (he z.2 _ _)

lemma sep_upper (x y : Plane) : sep x y ≤ 2*‖x-y‖ := by
  unfold sep
  have hu : |x.1-y.1| ≤ ‖x-y‖ := by simp [Prod.norm_def]
  have hv : |x.2-y.2| ≤ ‖x-y‖ := by simp [Prod.norm_def]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [sq_le_sq.mpr (hu.trans (le_abs_self _)), sq_le_sq.mpr (hv.trans (le_abs_self _))]

end Debye.Cross
