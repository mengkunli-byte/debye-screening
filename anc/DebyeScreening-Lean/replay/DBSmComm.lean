import DBAnnRing

/-! The smooth commutator, including its uniform grid error at the wall. -/
open MeasureTheory Finset Filter Topology Real
noncomputable section
namespace Debye.Grid

lemma bounded_sample (f : Test) : ∃ M : ℝ, 0 < M ∧ ∀ y, |f.1 y| ≤ M := by
  obtain ⟨M,h⟩ := f.2.2.exists_bound_of_continuous f.2.1.continuous
  exact ⟨1+|M|,by positivity,fun y => by
    rw [←Real.norm_eq_abs]
    exact (h y).trans (by linarith [le_abs_self M])⟩

lemma bounded_grad (q : Square) (f : Test) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N in atTop, Shell.grad (sampleAt q N f) ≤ M := by
  have h := (fd_sum q f Test.e₁).add (fd_sum q f Test.e₂)
  let A := (∫ x in q.inside, ((f.dir Test.e₁).1 x)^2) +
     (∫ x in q.inside, ((f.dir Test.e₂).1 x)^2)
  refine ⟨1+|A|,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    h.eventually (ge_mem_nhds (show A < 1+|A| by linarith [le_abs_self A]))] with N hn hN
  exact (bond_upper q.center (by unfold mesh; positivity : 0 < mesh N) f).trans hN

lemma bounded_Δ {q : Square} (f : Test) (hf : tsupport f.1 ⊆ q.inside) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ i, |Δ0 (sampleAt q N f) i| ≤ D * mesh N ^2 := by
  obtain ⟨B,hB,hb⟩ := bounded_sample f.lap
  refine ⟨1+B,by positivity,?_⟩
  filter_upwards [four_point f 1 zero_lt_one, Δ0_pick f hf] with N hn hl i
  rw [sampleAt,hl i]
  let y := loc q N i
  have h : |st f (mesh N) y - (-(mesh N)^2*f.lap.1 y)| ≤ mesh N ^2 * 1 := hn y
  have h' := abs_sub_abs_le_abs_sub (st f (mesh N) y) (-(mesh N)^2*f.lap.1 y)
  rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (mesh N))] at h'
  change |st f (mesh N) y| ≤ _
  linarith only [h,h',mul_le_mul_of_nonneg_left (hb y) (sq_nonneg (mesh N))]

lemma Δ0_inner {n : ℕ} (o : Plane) (a : ℝ) (f : Test) {i : Site n}
    (h : groundedEnds i = 0) :
    Δ0 (pick o a f) i = st f a (location o a i) := by
  obtain ⟨E,W,U,S,⟨hE,hE'⟩,⟨hW,hW'⟩,⟨hU,hU'⟩,⟨hS,hS'⟩,hl⟩ :=
    inside4 h (pick o a f)
  have he : location o a E = location o a i+(a,0) := by
    ext <;> simp [location,hE,hE']
    ring
  have hw : location o a W = location o a i-(a,0) := by
    ext <;> simp [location,← hW,hW']
    ring
  have hu : location o a U = location o a i+(0,a) := by
    ext <;> simp [location,hU,hU']
    ring
  have hs : location o a S = location o a i-(0,a) := by
    ext <;> simp [location,← hS,hS']
    ring
  change Δ0 (pick o a f) i = st f a (location o a i)
  simpa only [pick,he,hw,hu,hs,st] using hl

end Debye.Grid

namespace Debye.GreenCut
open Grid Radial
variable {q : Square} {x : Plane} {R : ℝ}
variable (C : GreenCut x R)

lemma χL_support (hx : x ∈ q.core R) :
    tsupport (C.χ.times C.L).1 ⊆ q.inside := by
  apply Set.Subset.trans _ (C.χ_support.trans (support_ball hx))
  exact closure_mono fun y hy h => hy (show C.χ.1 y * C.L.1 y = 0 by rw [h,zero_mul])

lemma smooth_bracket (hx : x ∈ q.core R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ u : Heights (order q N),
    |bracket (C.χd q N) (C.Ld q N) u - 2*π * ∑ i, testArray q N C.g i * u i| ≤
    ε * (mesh N ^ 2 * ∑ i, |u i|) := by
  let B := C.χ.times C.L
  filter_upwards [four_point B (ε/2) (half_pos hε), four_point C.L (ε/2) (half_pos hε),
    C.χd_wall hx, Δ0_pick B (C.χL_support hx)] with N hB hL hw hP u
  have h (i : Row q N) :
      |C.χd q N i * Δ0 (C.Ld q N) i - Δ0 (C.χd q N*C.Ld q N) i -
        2*π * testArray q N C.g i| ≤ ε * mesh N ^2 := by
    let y := loc q N i
    let a := mesh N
    have h₁ : |st B a y - (-(a^2)*B.lap.1 y)| ≤ a^2*(ε/2) := hB y
    have h₂ : |C.χ.1 y * (Δ0 (C.Ld q N) i - (-(a^2)*C.L.lap.1 y))| ≤ a^2*(ε/2) := by
      by_cases hg : groundedEnds i = 0
      · rw [Ld,sampleAt,Δ0_inner _ _ _ hg,abs_mul,abs_of_nonneg (C.range y).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (C.range y).2).trans (hL y)
      · rw [show C.χ.1 y = 0 from hw i hg,zero_mul,abs_zero]
        positivity
    have h₃ : Δ0 (C.χd q N*C.Ld q N) i = st B a y := hP i
    have h₄ : 2*π * testArray q N C.g i =
        a^2 * (B.lap.1 y - C.χ.1 y*C.L.lap.1 y) := by
      change 2*π * (a^2 * ((2*π)⁻¹ * (B.lap.1 y + -1 * (C.χ.1 y * C.L.lap.1 y)))) = _
      field_simp
      ring
    rw [h₃,h₄]
    change |C.χ.1 y * _ - _ - _| ≤ ε * a^2
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  simp only [bracket,Δ0_pair,Finset.mul_sum,← sum_sub_distrib,Pi.mul_apply]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
  convert mul_le_mul_of_nonneg_right (h i) (abs_nonneg (u i)) using 1
  · rw [←abs_mul]; congr 1; ring
  · ring

end Debye.GreenCut
