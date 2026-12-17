import DBPhaseRecovery
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace Debye.Recovery

/-! # Explicit sampling squares and their sharp dimension
The side counts may depend on the mesh and on the level. -/

abbrev Square (n : ℕ) := Fin n × Fin n

def uniformSquare (n : ℕ) (_ : Square n) : ℝ := 1/(n:ℝ)^2

lemma uniform_weights {n : ℕ} (hn : 0 < n) : Weights (uniformSquare n) where
  nonneg _ := by unfold uniformSquare; positivity
  norm := by
    simp only [uniformSquare, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp

variable {G : Type*} [NormedAddCommGroup G] {h r : ℝ} {n : ℕ}

/-- The coordinate projections of a square in the plane are 1-Lipschitz. -/
def Grid (h : ℝ) (x : Square n → G) : Prop :=
  ∀ i k, h*((i.1.val:ℝ) - k.1.val) ≤ ‖x i - x k‖ ∧
    h*((i.2.val:ℝ) - k.2.val) ≤ ‖x i - x k‖

private lemma cap_count (hh : 0 < h) {x : Square n → G} (g : Grid h x)
    (z : G) (hr : 0 < r) :
    ((univ.filter fun i => distH h (x i) z ≤ r).card : ℝ) ≤ (4*r/h)^2 := by
  let s := univ.filter fun i => distH h (x i) z ≤ r
  change (s.card : ℝ) ≤ _
  by_cases hs : s.Nonempty
  · obtain ⟨u,hu,hm⟩ := exists_min_image s (fun i => i.1.val) hs
    obtain ⟨v,hv,hn⟩ := exists_min_image s (fun i => i.2.val) hs
    have he (i) (hi : i ∈ s) : ‖x i-z‖ ≤ r ∧ h ≤ r :=
      max_le_iff.mp (mem_filter.mp hi).2
    have hd (i) (hi : i ∈ s) (k) (hk : k ∈ s) : ‖x i - x k‖ ≤ 2*r := by
      rw [← sub_sub_sub_cancel_right (x i) (x k) z]
      exact (norm_sub_le _ _).trans (by linarith [(he i hi).1, (he k hk).1])
    let L := ⌈2*r/h⌉₊ + 1
    let f (i : Square n) := (i.1.val-u.1.val, i.2.val-v.2.val)
    have key (a b : ℕ) (hab : b ≤ a) (hk : h*((a:ℝ) - b) ≤ 2*r) : a-b < L := by
      suffices a-b ≤ ⌈2*r/h⌉₊ from Nat.lt_succ_of_le this
      rw [← Nat.cast_le (α:=ℝ), Nat.cast_sub hab]
      exact ((le_div_iff₀' hh).mpr hk).trans (Nat.le_ceil _)
    have mp : Set.MapsTo f (s: Set _) ((range L ×ˢ range L : Finset _) : Set _) := by
      intro i hi
      rw [mem_coe, mem_product, mem_range, mem_range]
      exact ⟨key _ _ (hm i hi) ((g i u).1.trans (hd i hi u hu)),
        key _ _ (hn i hi) ((g i v).2.trans (hd i hi v hv))⟩
    have inj : Set.InjOn f (s : Set _) := by
      intro i hi k hk hik
      have h₁ := congrArg Prod.fst hik
      have h₂ := congrArg Prod.snd hik
      apply Prod.ext
      · apply Fin.ext
        exact (Nat.sub_add_cancel (hm i hi)).symm.trans
          ((congrArg (· + u.1.val) h₁).trans (Nat.sub_add_cancel (hm k hk)))
      · apply Fin.ext
        exact (Nat.sub_add_cancel (hn i hi)).symm.trans
          ((congrArg (· + v.2.val) h₂).trans (Nat.sub_add_cancel (hn k hk)))
    have hc := card_le_card_of_injOn f mp inj
    rw [card_product, card_range, ← sq] at hc
    have hrh := (he u hu).2
    have hx : (L:ℝ) ≤ 4*r/h := by
      unfold L
      rw [Nat.cast_add, Nat.cast_one]
      have h₁ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*r/h)
      have h₂ := (one_le_div hh).mpr hrh
      linarith [show 2*r/h = 2*(r/h) by ring, show 4*r/h = 4*(r/h) by ring]
    exact (show (s.card:ℝ) ≤ (L:ℝ)^2 by exact_mod_cast hc).trans
      (pow_le_pow_left₀ (by positivity) hx 2)
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp; positivity

lemma Grid.spread (hh : 0 < h) {x : Square n → G} (g : Grid h x) :
    Spread (uniformSquare n) x h (16 / ((n:ℝ)*h)^2) := by
  intro z r hr
  simp only [uniformSquare, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (cap_count hh g z hr)
    (show 0 ≤ 1/(n:ℝ)^2 by positivity)).trans ?_
  apply le_of_eq
  rw [mul_pow]
  ring


abbrev Plane := EuclideanSpace ℝ (Fin 2)

def grid (h : ℝ) (n : ℕ) (i : Square n) : Plane :=
  EuclideanSpace.single 0 (h*i.1.val) + EuclideanSpace.single 1 (h*i.2.val)

lemma grid_regular (h : ℝ) (n : ℕ) : Grid h (grid h n) := by
  intro i j
  constructor
  · have hc := PiLp.norm_apply_le (grid h n i-grid h n j) 0
    simp [grid, Real.norm_eq_abs] at hc
    rw [mul_sub]; exact (le_abs_self _).trans hc
  · have hc := PiLp.norm_apply_le (grid h n i-grid h n j) 1
    simp [grid, Real.norm_eq_abs] at hc
    rw [mul_sub]; exact (le_abs_self _).trans hc

def width (h r : ℝ) : ℕ := ⌈r/(20*h)⌉₊

lemma width_pos (hh : 0 < h) (hr : 0 < r) : 0 < width h r :=
  Nat.ceil_pos.mpr (by positivity)

lemma jitter_norm (hh : 0 < h) (i : Square (width h r)) :
    ‖grid h _ i‖ ≤ r/10 := by
  have hi := (lt_div_iff₀ (by positivity : 0 < 20*h)).mp
    (Nat.lt_ceil.mp (show i.1.val < ⌈r/(20*h)⌉₊ from i.1.isLt))
  have hj := (lt_div_iff₀ (by positivity : 0 < 20*h)).mp
    (Nat.lt_ceil.mp (show i.2.val < ⌈r/(20*h)⌉₊ from i.2.isLt))
  unfold grid
  refine (norm_add_le _ _).trans ?_
  rw [PiLp.norm_single, PiLp.norm_single,
     Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
     abs_of_nonneg (by positivity)]
  linarith

lemma jitter_spread (hh : 0 < h) (hr : 0 < r) :
    Spread (uniformSquare (width h r)) (grid h (width h r)) h (6400/r^2) := by
  have hw := width_pos hh hr
  have hb : r ≤ 20 * (width h r * h) := by
    have hl := Nat.le_ceil (r/(20*h))
    rw [div_le_iff₀ (by positivity : 0 < 20*h)] at hl
    unfold width; linarith
  have he : 16 / ((width h r:ℝ)*h)^2 ≤ 6400/r^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_le_pow_left₀ hr.le hb 2]
  intro u t ht
  exact ((grid_regular h _).spread hh u t ht).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))

end Debye.Recovery
