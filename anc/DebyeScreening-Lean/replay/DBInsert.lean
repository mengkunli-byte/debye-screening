import DBBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open MeasureTheory Filter Topology
noncomputable section
namespace Debye

namespace Insert

/-- A remainder usable without exchanging a thermodynamic limit and differentiation. -/
theorem exp_remainder (z : ℝ) :
    |Real.exp z - 1 - z| ≤ 2 * z^2 * Real.exp |z| := by
  have he : 1 ≤ Real.exp |z| := Real.one_le_exp (abs_nonneg z)
  by_cases hz : |z| ≤ 1
  · refine (Real.abs_exp_sub_one_sub_id_le hz).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg z)]
  have h2 : 1 ≤ z^2 := by nlinarith [sq_abs z]
  have h1 := Real.exp_le_exp.mpr (le_abs_self z)
  have h3 := Real.add_one_le_exp |z|
  have h4 := Real.add_one_le_exp z
  rw [abs_le]
  constructor <;> nlinarith [neg_le_abs z, mul_le_mul_of_nonneg_right h2 (Real.exp_pos |z|).le]

def budget (u v : ℝ) := |u| * v^2 * Real.exp |v|

theorem perturb (u v : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    u * Real.exp (-s*v) ≤ (u - s*(u*v)) + 2 * s^2 * budget u v := by
  have ha : |-s*v| ≤ |v| := by
    rw [abs_mul, abs_neg, abs_of_nonneg hs]
    exact mul_le_of_le_one_left (abs_nonneg v) hs'
  have h₁ := (le_abs_self (u * (Real.exp (-s*v) - 1 - -s*v)))
  rw [abs_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left ((exp_remainder (-s*v)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha)
      (show 0 ≤ 2*(-s*v)^2 by positivity))) (abs_nonneg u)
  unfold budget
  linarith [h₁.trans h₂]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite-volume, two-copy insertion estimate. The sign convention in
hord uses *negative* local perturbations only. -/
theorem slope_bound (μ : Measure Ω) {H T : Ω → ℝ}
    (hi : Integrable H μ) (hit : Integrable (fun x => H x * T x) μ)
    (hb : Integrable (fun x => budget (H x) (T x)) μ)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (he : Integrable (fun x => H x * Real.exp (-s * T x)) μ)
    (hord : 0 ≤ ∫ x, H x * Real.exp (-s * T x) ∂μ) :
    s * (∫ x, H x * T x ∂μ) ≤
      (∫ x, H x ∂μ) + 2 * s^2 * ∫ x, budget (H x) (T x) ∂μ := by
  have hit' : Integrable (fun x => s * (H x * T x)) μ := hit.const_mul _
  have hd : Integrable (fun x => H x - s * (H x * T x)) μ := hi.sub hit'
  have hb' : Integrable (fun x => 2 * s^2 * budget (H x) (T x)) μ := hb.const_mul _
  have hm : 0 ≤ ∫ x, (H x - s * (H x * T x)) + 2 * s^2 * budget (H x) (T x) ∂μ :=
    hord.trans (integral_mono he (hd.add hb') (fun x => perturb _ _ hs hs'))
  rw [integral_add hd hb', integral_sub hi hit', integral_const_mul, integral_const_mul] at hm
  linarith

def diff (F : Ω → ℝ) (z : Ω × Ω) := F z.1 - F z.2
def total (X : Ω → ℝ) (z : Ω × Ω) := X z.1 + X z.2

variable {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {F X : Ω → ℝ}

theorem minus_integral (hμ : Integrable F μ) (hν : Integrable F ν) :
    (∫ z, diff F z ∂μ.prod ν) = (∫ x, F x ∂μ) - (∫ x, F x ∂ν) := by
  unfold diff
  rw [integral_sub (hμ.comp_fst ν) (hν.comp_snd μ)]
  have h1 := integral_prod_mul (μ := μ) (ν := ν) F (fun _ => (1 : ℝ))
  have h2 := integral_prod_mul (μ := μ) (ν := ν) (fun _ => (1 : ℝ)) F
  simp only [one_mul, mul_one, integral_const, probReal_univ, smul_eq_mul] at h1 h2
  rw [h1,h2]

theorem mixed_integral (hμ : Integrable F μ) (hν : Integrable F ν)
    (hxμ : Integrable X μ) (hxν : Integrable X ν)
    (hcμ : Integrable (fun x => F x * X x) μ) (hcν : Integrable (fun x => F x * X x) ν) :
    Integrable (fun z => diff F z * total X z) (μ.prod ν) ∧
    (∫ z, diff F z * total X z ∂μ.prod ν) =
      ((∫ x, F x * X x ∂μ) - (∫ x, F x * X x ∂ν)) +
      ((∫ x, F x ∂μ) * (∫ x, X x ∂ν) - (∫ x, X x ∂μ) * ∫ x, F x ∂ν) := by
  have he : (fun z => diff F z * total X z) =
      (fun z => diff (fun x => F x * X x) z + (F z.1 * X z.2 - X z.1 * F z.2)) := by
    funext z
    unfold diff total
    ring
  have h1 : Integrable (diff (fun x => F x * X x)) (μ.prod ν) :=
    (hcμ.comp_fst ν).sub (hcν.comp_snd μ)
  have h2 : Integrable (fun z : Ω × Ω => F z.1 * X z.2 - X z.1 * F z.2) (μ.prod ν) :=
    (hμ.mul_prod hxν).sub (hxμ.mul_prod hν)
  rw [he]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, minus_integral hcμ hcν,
    integral_sub (hμ.mul_prod hxν) (hxμ.mul_prod hν), integral_prod_mul, integral_prod_mul]

/-- The two properties supplied by uniform vertex exponential estimates
and by Ginibre comparison after a small local decrease of activity. -/
structure Bound (μ ν : Measure Ω) (F X : Ω → ℝ) (r b : ℝ) : Prop where
  int_cost : Integrable (fun z => budget (diff F z) (total X z)) (μ.prod ν)
  cost : (∫ z, budget (diff F z) (total X z) ∂μ.prod ν) ≤ b
  exp_int : ∀ s, 0 < s → s < r →
    Integrable (fun z => diff F z * Real.exp (-s * total X z)) (μ.prod ν)
  order : ∀ s, 0 < s → s < r →
    0 ≤ ∫ z, diff F z * Real.exp (-s * total X z) ∂μ.prod ν

theorem Bound.bound {r b : ℝ} (h : Bound μ ν F X r b)
    (hμ : Integrable F μ) (hν : Integrable F ν)
    (hxμ : Integrable X μ) (hxν : Integrable X ν)
    (hcμ : Integrable (fun x => F x * X x) μ) (hcν : Integrable (fun x => F x * X x) ν)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hsr : s < r) :
    s * (((∫ x, F x * X x ∂μ) - (∫ x, F x * X x ∂ν)) +
      ((∫ x, F x ∂μ) * (∫ x, X x ∂ν) - (∫ x, X x ∂μ) * ∫ x, F x ∂ν)) ≤
      (∫ x, F x ∂μ) - (∫ x, F x ∂ν) + 2 * s^2 * b := by
  obtain ⟨hi,he⟩ := mixed_integral hμ hν hxμ hxν hcμ hcν
  have hid : Integrable (diff F) (μ.prod ν) := (hμ.comp_fst ν).sub (hν.comp_snd μ)
  rw [← he, ← minus_integral hμ hν]
  exact le_trans (slope_bound _ hid hi h.int_cost hs.le hs' (h.exp_int s hs hsr)
    (h.order s hs hsr)) (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.cost (by positivity)))

/-- A common limiting first moment and a common limiting lower product
determine the sign of the limiting augmented product. No differentiability
of an infinite-volume law is assumed. -/
theorem insert_le {ι : Type*} {l : Filter ι} [l.NeBot]
    (μ ν : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {f x d n r b : ℝ} (hr : 0 < r)
    (hu : ∀ᶠ i in l, Bound (μ i) (ν i) F X r b)
    (hi : ∀ᶠ i in l, Integrable F (μ i) ∧ Integrable F (ν i) ∧
      Integrable X (μ i) ∧ Integrable X (ν i) ∧
      Integrable (fun a => F a * X a) (μ i) ∧ Integrable (fun a => F a * X a) (ν i))
    (fμ : Tendsto (fun i => ∫ a, F a ∂μ i) l (𝓝 f))
    (fν : Tendsto (fun i => ∫ a, F a ∂ν i) l (𝓝 f))
    (xμ : Tendsto (fun i => ∫ a, X a ∂μ i) l (𝓝 x))
    (xν : Tendsto (fun i => ∫ a, X a ∂ν i) l (𝓝 x))
    (dμ : Tendsto (fun i => ∫ a, F a * X a ∂μ i) l (𝓝 d))
    (nν : Tendsto (fun i => ∫ a, F a * X a ∂ν i) l (𝓝 n)) :
    d ≤ n := by
  have haux : ∀ᶠ s : ℝ in 𝓝[>] 0, d - n ≤ 2 * s * b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))]
      with s hs hsr hs'
    have ha := ((dμ.sub nν).add ((fμ.mul xν).sub (xμ.mul fν))).const_mul s
    have hb := (fμ.sub fν).add_const (2*s^2*b)
    have hw := le_of_tendsto_of_tendsto ha hb (by
      filter_upwards [hu, hi] with i hc hi'
      obtain ⟨a1,a2,a3,a4,a5,a6⟩ := hi'
      exact hc.bound a1 a2 a3 a4 a5 a6 hs (le_of_lt hs') hsr)
    apply (mul_le_mul_iff_right₀ (show 0 < s from hs)).mp
    linarith
  have h0 : Tendsto (fun s : ℝ => 2 * s * b) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (ht.const_mul 2).mul_const b
  exact sub_nonpos.mp (ge_of_tendsto h0 haux)

end Insert
end Debye

