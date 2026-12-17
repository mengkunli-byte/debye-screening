import DBRatioCacc
open Finset
noncomputable section
namespace Debye.Grid
open Poisson

variable {Q q : Square} {j k : ℕ} {s : Fin j}
    {P : SquareBlock (order Q j) k} {d : ℝ}

structure Panel (Q q : Square) {j k : ℕ} (s : Fin j)
    (P : SquareBlock (order Q j) k) : Prop where
  scale : 8 ≤ j
  lower : j ≤ k
  upper : (k:ℝ) * mesh j ≤ 2*(q.radius+3)
  sites : ∀ i,inner Q q s i ↔ i ∈ P.points

theorem panels (Q q : Square) (hj : 8 ≤ j) (s : Fin j)
    (hQ : ‖q.center‖ + q.radius + 10 ≤ Q.clearance) :
    ∃ P : SquareBlock (order Q j) (edgeLen q s), Panel Q q s P := by
  obtain ⟨P,hP⟩ := in_box Q q s hQ
  have ht := (depth_size q s).1
  have hJ : 0 < (j:ℝ) := by exact_mod_cast s.pos
  refine ⟨P,hj,by unfold edgeLen; omega,?_,hP⟩
  rw [mesh,←div_eq_mul_inv,div_le_iff₀ hJ,edgeLen,Nat.cast_sub (by omega)]
  push_cast
  linarith only [(depth_size q s).2]

def clip (t : ℝ) := min 1 (max 0 t)

def cutoff (Q q : Square) (j : ℕ) (i : Site (order Q j)) :=
  clip (4*(q.radius + 3/2 - level Q q j i))

lemma clip_lip {x y : ℝ} : |clip x-clip y| ≤ |x-y| := by
  unfold clip
  rw [abs_le]
  have h1 := le_abs_self (x-y)
  have h2 := neg_le_abs (x-y)
  constructor <;> cases le_total 0 x <;> cases le_total 0 y <;>
    cases le_total 1 x <;> cases le_total 1 y <;>
    simp_all only [min_eq_left,min_eq_right,max_eq_left,max_eq_right,zero_le_one] <;>
    linarith

namespace Panel
variable (h : Panel Q q s P)
include h

lemma small : mesh j ≤ 1/8 := by
  have hu : (8:ℝ) ≤ j := by exact_mod_cast h.scale
  rw [mesh,one_div]
  exact inv_anti₀ (by norm_num) hu

lemma deep {i : Site (order Q j)} (hi : distCell Q q j i ≤ q.radius+1) :
    level Q q j i ≤ q.radius+5/4 := by
  linarith only [hi,(level_margin Q q s.pos i).2,h.small]

lemma one {i : Site (order Q j)} (hi : distCell Q q j i ≤ q.radius+1) :
    cutoff Q q j i = 1 := by
  exact min_eq_left (le_max_of_le_right (by linarith only [h.deep hi]))

omit h in
lemma active {i : Site (order Q j)} (hi : cutoff Q q j i ≠ 0) :
    level Q q j i < q.radius + 3/2 := by
  by_contra! hx
  exact hi (by rw [cutoff,clip,max_eq_left (by linarith only [hx]),min_eq_right zero_le_one])

lemma outside {p : Site (order Q j)} (hp : p ∉ P.points) :
    q.radius+2 < level Q q j p :=
  lt_of_le_of_lt (le_add_of_nonneg_right (by positivity))
    (not_le.mp (mt (h.sites p).mp hp))

lemma zero {i : Site (order Q j)} (hi : i ∉ P.points) :
    cutoff Q q j i = 0 := by
  by_contra hu
  linarith only [h.outside hi,active hu]

lemma inside {i : Site (order Q j)} (hi : level Q q j i ≤ q.radius+7/4) :
    i ∈ P.points := by
  by_contra hu
  linarith only [h.outside hu,hi]

lemma near (hd : 0 < d) {p : Site (order Q j)} (hp : p ∉ P.points)
    {i : Site (order Q j)} (hi : level Q q j i ≤ q.radius+7/4) :
    |P.response d p i| ≤ 32 * mesh j := by
  have hm : 0 ≤ mesh j := by unfold mesh; positivity
  have hx := level_le Q q i p
  rw [dist_sym] at hx
  have h1 : 1/4 ≤ (1+Poisson.dist (node i) (node p)) * mesh j := by
    rw [add_mul,one_mul]
    linarith only [hx,h.outside hp,hi,hm]
  have hl := mul_le_mul_of_nonneg_left h1 (abs_nonneg (P.response d p i))
  have hu := mul_le_mul_of_nonneg_right (P.response_estimate hd hp i (h.inside hi)) hm
  linarith only [hl,hu]

end Panel
end Debye.Grid
