import DBRatioLayer

/-! The discrete radius average for separated local observables.
No rounding of circle areas or continuum limit is used. -/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Grid

lemma touch {q : Square} {y : Plane} (hy : ‖y-q.center‖ ≤ q.radius+3) :
    ∃ x ∈ q.closed, ‖x-y‖ ≤ 3 := by
  have hr := q.pos
  let t := q.radius/(q.radius+3)
  refine ⟨t • (y-q.center) + q.center,?_,?_⟩
  · change ‖_ - q.center‖ ≤ q.radius
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ t by unfold t; positivity)]
    exact (mul_le_mul_of_nonneg_left hy (by unfold t; positivity : 0 ≤ t)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  rw [show t • (y-q.center) + q.center - y = (t-1) • (y-q.center) by
    rw [sub_smul,one_smul]; abel]
  have he : t-1 = -(3/(q.radius+3)) := by unfold t; field_simp; ring
  rw [he,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq
    (div_mul_cancel₀ _ (by positivity))

lemma apart {q r : Square} {D : ℝ} (hs : Separated q r D) (hd : 10 ≤ D)
    {y : Plane} (hy : ‖y-q.center‖ ≤ q.radius+3) (hz : ‖y-r.center‖ ≤ r.radius+3) :
    False := by
  obtain ⟨x,hx,h1⟩ := touch hy
  obtain ⟨z,hz,h2⟩ := touch hz
  have hh : ‖x-z‖ ≤ 6 := by
    rw [show x-z = (x-y)-(z-y) by abel]
    exact (norm_sub_le _ _).trans (by linarith only [h1,h2])
  have ha : |x.1-z.1| ≤ 6 := (le_max_left _ _).trans hh
  have hb : |x.2-z.2| ≤ 6 := (le_max_right _ _).trans hh
  have hu := hd.trans (hs x hx z hz)
  have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hu 2
  rw [sep,Real.sq_sqrt (by positivity)] at hv
  nlinarith only [hv,pow_le_pow_left₀ (abs_nonneg _) ha 2,pow_le_pow_left₀
    (abs_nonneg _) hb 2,sq_abs (x.1-z.1),sq_abs (x.2-z.2)]

variable (Q q : Square) {j : ℕ}

def patchRadius (s : Fin j) := q.radius + 2 + (s.val:ℝ)/j

def inner (s : Fin j) (i : Site (order Q j)) :=
  level Q q j i ≤ patchRadius q s

def rim (s : Fin j) (i : Site (order Q j)) :=
  ¬inner Q q s i ∧ level Q q j i ≤ patchRadius q s + mesh j

def collarRate (M : ℝ) (s : Fin j) (i : Site (order Q j)) :=
  if rim Q q s i then M*mesh j else 0

def Local (j : ℕ) (f : Heights (order Q j) → ℝ) : Prop :=
  ∀ x y, (∀ i,distCell Q q j i ≤ q.radius+1 → x i = y i) → f x = f y

theorem rim_bound (s : Fin j) : patchRadius q s + mesh j ≤ q.radius+3 := by
  have hj : 0 < (j:ℝ) := by exact_mod_cast s.pos
  rw [patchRadius,mesh,add_assoc,←one_div,←add_div]
  have h : (s.val:ℝ)+1 ≤ j := by exact_mod_cast s.isLt
  linarith only [(div_le_one hj).mpr h]

theorem inner_bound {s : Fin j} {i} (h : inner Q q s i) :
    distCell Q q j i ≤ q.radius+3 :=
  ((level_margin Q q s.pos i).1.trans h).trans ((le_add_of_nonneg_right (by unfold mesh; positivity)).trans (rim_bound q s))

theorem rim_single (i : Site (order Q j)) {s r : Fin j}
    (hs : rim Q q s i) (hr : rim Q q r i) : s = r := by
  have ht (u v : Fin j) (h : u < v) : patchRadius q u + mesh j ≤ patchRadius q v := by
    rw [patchRadius,patchRadius,mesh,add_assoc,←one_div,←add_div]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (by exact_mod_cast (show u.val+1 ≤ v.val from h)) (Nat.cast_nonneg _)) _
  rcases lt_trichotomy s r with h|h|h
  · exact False.elim (hr.1 (hs.2.trans (ht s r h)))
  · exact h
  exact False.elim (hs.1 (hr.2.trans (ht r s h)))

theorem averaged_load (hj : 4 ≤ j) {P : SquareBlock (order Q j) (tube q j)}
    (hP : Encloses Q q j P) {M : ℝ} (hM : 0 ≤ M) (i : Site (order Q j)) :
    (∑ s : Fin j, mesh j * collarRate Q q M s i) ≤ M*(2*q.radius+9)^2 * P.vec i := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  by_cases hx : ∃ s : Fin j,rim Q q s i
  · obtain ⟨s,hs⟩ := hx
    have he := hP.2 i ((level_margin Q q s.pos i).1.trans (hs.2.trans (rim_bound q s)))
    rw [sum_eq_single_of_mem s (mem_univ _) (fun r _ hr => by
      have hn : ¬rim Q q r i := fun h => hr (rim_single Q q i h hs)
      simp [collarRate,hn]),
      collarRate,ite_eq_left hs,SquareBlock.vec,ite_eq_left he,mesh]
    have h0 : 0 < (tube q j:ℝ) := hj'.trans_le (by exact_mod_cast (tube_size q hj).1)
    have h1 := pow_le_pow_left₀ h0.le (tube_size q hj).2 2
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h1 hM]
  push Not at hx
  simp only [collarRate,hx,↓reduceIte,mul_zero,sum_const_zero]
  exact mul_nonneg (by positivity) (P.vec_nonneg i)

end Debye.Grid
