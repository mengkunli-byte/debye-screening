import DBRatioBase

/-! §5.3. Determinant cancellation for two conditional patch weights.
The sample space is not required to be discrete. -/
open MeasureTheory Finset
noncomputable section
namespace Debye
def inc (Z : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  Real.log (Z (i+1) (j+1)) - Real.log (Z i (j+1)) -
  (Real.log (Z (i+1) j) - Real.log (Z i j))

/-- Two-dimensional summation of the insertion cost. This also applies to
the quotient at mass zero with the common-offset correction at (0,0). -/
theorem pin_bound (Z t : ℕ → ℕ → ℝ) (m n : ℕ)
    (H : ∀ i < m, ∀ j < n, inc Z i j ≤ t i j) :
    Real.log (Z m n) - Real.log (Z 0 n) -
     (Real.log (Z m 0) - Real.log (Z 0 0)) ≤
       ∑ i ∈ range m, ∑ j ∈ range n, t i j := by
  have hmn : (∑ i ∈ range m, ∑ j ∈ range n, inc Z i j) ≤
       ∑ i ∈ range m, ∑ j ∈ range n, t i j :=
    sum_le_sum fun i hi => sum_le_sum fun j hj =>
      H i (mem_range.mp hi) j (mem_range.mp hj)
  apply le_trans (le_of_eq ?_) hmn
  have hrow (i : ℕ) :
      ∑ j ∈ range n, inc Z i j =
        (Real.log (Z (i+1) n) - Real.log (Z i n)) -
        (Real.log (Z (i+1) 0) - Real.log (Z i 0)) :=
    sum_range_sub (fun j => Real.log (Z (i+1) j) - Real.log (Z i j)) n
  simp_rw [hrow]
  rw [sum_sub_distrib, sum_range_sub (fun i => Real.log (Z i n)),
      sum_range_sub (fun i => Real.log (Z i 0))]


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Zero, left, right, and joint pinned partition integrals of two
    patches above a common exterior measure. -/
def mixedPin (μ : Measure Ω) (a b : ℝ) (X Y : Ω → ℝ) :=
  ∫ ω, (a * X ω) * (b * Y ω) ∂μ

def onePin (μ : Measure Ω) (a : ℝ) (X : Ω → ℝ) := ∫ ω, a * X ω ∂μ

theorem mixedPin_eq (a b : ℝ) (X Y : Ω → ℝ) :
    mixedPin μ a b X Y = (a * b) * (∫ ω, X ω * Y ω ∂μ) := by
  rw [mixedPin, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by ring

theorem onePin_eq (a : ℝ) (X : Ω → ℝ) :
    onePin μ a X = a * (∫ ω, X ω ∂μ) := integral_const_mul _ _

/-- The old normalizer and both (possibly divergent) patch determinants
    factor out of the mixed logarithmic difference before taking any limit. -/
theorem log_cancel {a b w : ℝ} {X Y : Ω → ℝ}
    (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < ∫ ω, X ω ∂μ) (hy : 0 < ∫ ω, Y ω ∂μ)
    (hxy : 0 < ∫ ω, X ω * Y ω ∂μ) :
    Real.log (w * mixedPin μ a b X Y) - Real.log (w * onePin μ b Y) -
      (Real.log (w * onePin μ a X) - Real.log w) =
    Real.log ((∫ ω, X ω * Y ω ∂μ) / ((∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ))) := by
  rw [mixedPin_eq, onePin_eq, onePin_eq,
    ← Real.log_div (by positivity) (by positivity),
    ← Real.log_div (by positivity) hw.ne',
    ← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

theorem PosAssoc.log_cost [Preorder Ω] [IsFiniteMeasure μ]
    (h : PosAssoc μ) {U V X Y : Ω → ℝ}
    (iU : MemLp U 2 μ) (iV : MemLp V 2 μ) (iX : MemLp X 2 μ) (iY : MemLp Y 2 μ)
    (hU : Monotone (U + X)) (hu : Monotone (U - X))
    (hV : Monotone (V + Y)) (hv : Monotone (V - Y))
    {w a b c : ℝ} (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : c ≤ ∫ ω, X ω ∂μ) (hy : c ≤ ∫ ω, Y ω ∂μ)
    (hxy : 0 < ∫ ω, X ω * Y ω ∂μ) :
    Real.log (w * mixedPin μ a b X Y) - Real.log (w * onePin μ b Y) -
      (Real.log (w * onePin μ a X) - Real.log w) ≤ covar μ U V / c^2 := by
  have hp := hc.trans_le hx
  have hq := hc.trans_le hy
  have hprod : c^2 ≤ (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) := by
    rw [pow_two]
    exact mul_le_mul hx hy hc.le hp.le
  have henv := h.envelope iU iV iX iY hU hu hV hv
  have hn := (abs_nonneg _).trans henv
  rw [log_cancel hw ha hb hp hq hxy]
  apply (Real.log_le_sub_one_of_pos (div_pos hxy (mul_pos hp hq))).trans
  rw [← div_self (mul_pos hp hq).ne', ← sub_div]
  exact (div_le_div_of_nonneg_right ((le_abs_self _).trans henv)
    (mul_nonneg hp.le hq.le)).trans
       (div_le_div_of_nonneg_left hn (by positivity) hprod)

end Debye

