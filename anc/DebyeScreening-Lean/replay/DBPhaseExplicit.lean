import DBRecoveryGrid

open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace Debye.Recovery

/-! # A concrete predictor on a finite planar cloud
The cloud consists solely of the vertices of the explicit two-step walks.
If D/2^n and the starting point are on the mesh all extra vertices are too. -/

def stepVector (D : Plane) (j : ℕ) := (1/(2*2^j):ℝ) • D
def radius (D : Plane) (j : ℕ) := ‖D‖/(2*2^j)

def trail (h : ℝ) (D : Plane) (j : ℕ) : Walk Plane (Square (width h (radius D j))) where
  node t := t • (stepVector D j + stepVector D j)
  bend t l := grid h _ l + (t • (stepVector D j + stepVector D j) + stepVector D j)

lemma stepVector_norm (D : Plane) (j : ℕ) : ‖stepVector D j‖ = radius D j := by
  rw [stepVector, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), radius]
  ring

lemma trail_stop (h : ℝ) (D : Plane) (j : ℕ) :
    (trail h D j).node (2^j) = D := by
  simp only [trail, stepVector, ← two_smul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hs : (↑(2^j:ℕ) : ℝ) * (2 * (1/(2*2^j):ℝ)) = 1 := by
    push_cast; field_simp
  rw [hs, one_smul]

variable {I : Type*} {S : Set Plane} {x : I → Plane} {h : ℝ} {D : Plane} {j n : ℕ}

lemma trail_bounds (hh : 0 < h) (D : Plane) (j t : ℕ)
    (l : Square (width h (radius D j))) :
    ‖(trail h D j).bend t l - (trail h D j).node t‖ ≤ 2 * radius D j ∧
    ‖(trail h D j).bend t l - (trail h D j).node (t+1)‖ ≤ 2 * radius D j := by
  have hn := jitter_norm hh l
  have hr := (stepVector_norm D j).symm
  have h₀ : 0 ≤ radius D j := hr.symm ▸ norm_nonneg _
  dsimp only [trail]
  rw [succ_nsmul]
  set a := stepVector D j
  set z := t • (a+a)
  set v := grid h _ l
  rw [show v + (z+a) - z = v + a by abel,
    show v + (z+a) - (z+(a+a)) = v - a by abel]
  constructor
  · exact (norm_add_le v a).trans (by linarith)
  · exact (norm_sub_le v a).trans (by linarith)

def Visits (S : Set Plane) (x : I → Plane) (D : Plane) (h : ℝ) (n : ℕ) : Prop :=
  ∀ j < n, (∀ t ≤ 2^j, ∀ i, x i + (trail h D j).node t ∈ S) ∧
    (∀ t < 2^j, ∀ i l, x i + (trail h D j).bend t l ∈ S)

lemma trail_admissible (hh : 0 < h) (hr : h ≤ radius D j) (hj : j < n)
    (hv : Visits S x D h n) :
    Admissible S x (uniformSquare (width h (radius D j))) (trail h D j)
      (2^j) D h 6400 (radius D j) where
  start := by simp [trail]
  stop := trail_stop h D j
  nodes := (hv j hj).1
  bends := (hv j hj).2
  length₀ := fun t _ l => (trail_bounds hh D j t l).1
  length₁ := fun t _ l => (trail_bounds hh D j t l).2
  spread := fun t _ => (jitter_spread hh (hh.trans_le hr)).shift
    (t • (stepVector D j + stepVector D j) + stepVector D j)
  radius := hr

open Classical in
def logKernel (α e h : ℝ) (a b : Plane) : ℝ :=
  -(α * Real.log (distH h a b)) + if a=b then e else 0

lemma exact_potential (α e : ℝ) (hh : 0 < h) (a b : Plane) :
    Potential α |e| h (distH h a b) (logKernel α e h a b) := by
  refine ⟨le_max_right _ _, ?_⟩
  have hd : 0 < distH h a b := hh.trans_le (le_max_right _ _)
  by_cases he : a=b
  · subst b
    simp [logKernel, distH, max_eq_right hh.le, hh.ne']
  · rw [logKernel, ite_eq_right he, add_zero, neg_add_cancel, abs_zero]
    positivity

lemma radius_le {n : ℕ} (hj : j < n) (hh : 0 < h) (hr : (2:ℝ)^n*h ≤ ‖D‖) :
    h ≤ radius D j := by
  have h₁ : (2:ℝ)^(j+1) ≤ 2^n := pow_le_pow_right₀ (by norm_num) hj
  rw [pow_succ] at h₁
  rw [radius, le_div_iff₀ (by positivity)]
  exact (show h*(2*2^j) ≤ (2:ℝ)^n*h by nlinarith).trans hr

/-- The square sampling version, with the exact finite logarithmic covariance. -/
theorem translated_square
    {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [BorelSpace V] {μ : Measure V} [IsGaussian μ]
    {F : Plane → StrongDual ℝ V}
    {M : ℕ} {x₀ : Plane} {α e : ℝ}
    (hm : 0 < M) (hn : 0 < n) (hh : 0 < h)
    (ha : 0 ≤ α) (ht : α < 2)
    (hr : (2:ℝ)^n*h ≤ ‖D‖)
    (hv : Visits S (fun i => grid h M i+x₀) D h n)
    (hc : ∀ a ∈ S, ∀ b ∈ S, (∫ f, (F b - F a) f ∂μ) = 0)
    (hk : ∀ a ∈ S, ∀ b ∈ S, ∀ x ∈ S, ∀ y ∈ S,
      cov[⇑(F b - F a), ⇑(F y - F x); μ] =
       logKernel α e h a x - logKernel α e h a y -
       (logKernel α e h b x - logKernel α e h b y)) :
    ∃ P : (Plane → ℝ × ℝ) → ℝ, Continuous P ∧
      (∀ φ ψ, Set.EqOn φ ψ S → P φ = P ψ) ∧
      ∀ c : V → ℝ,
       (∫ f, (P (phases F f (c f)) -
           target F (uniformSquare M) (fun i => grid h M i+x₀) D f)^2 ∂μ)
       ≤ 3*(pairConst α |e| (16/(M*h)^2) 6400 * ‖D‖^2)/n := by
  have H : LogPatch μ F S (logKernel α e h) α |e| h :=
    ⟨hh,ha,ht,abs_nonneg _,fun a _ b _ => exact_potential α e hh a b,hc,hk⟩
  exact H.continuous_predictor (q':=fun j => uniformSquare (width h (radius D j)))
    (v:=trail h D) (uniform_weights hm)
    (fun _ hj => uniform_weights (width_pos hh (hh.trans_le (radius_le hj hh hr))))
    (by positivity) (by norm_num) hn (((grid_regular h M).spread hh).shift x₀)
    (fun j hj => trail_admissible hh (radius_le hj hh hr) hj hv)

end Debye.Recovery
