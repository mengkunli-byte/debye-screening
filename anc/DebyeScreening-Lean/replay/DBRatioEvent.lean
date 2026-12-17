import DBRatioBase

/-! The finite cover estimates of §6 on general sample spaces. -/
open MeasureTheory Finset
noncomputable section
namespace Debye

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

def hit (s : Set Ω) : Ω → ℝ := s.indicator 1

omit [MeasurableSpace Ω] in
lemma hit_pos (s : Set Ω) : 0 ≤ hit s := by
  intro ω
  by_cases h : ω ∈ s <;> simp [hit, h]

omit [MeasurableSpace Ω] in
lemma hit_mem {s : Set Ω} {ω : Ω} (h : ω ∈ s) : hit s ω = 1 := by simp [hit, h]

omit [MeasurableSpace Ω] in
lemma hit_out {s : Set Ω} {ω : Ω} (h : ω ∉ s) : hit s ω = 0 := by simp [hit, h]

omit [MeasurableSpace Ω] in
lemma hit_mul (s t : Set Ω) : hit s * hit t = hit (s ∩ t) := by
  funext ω
  by_cases h : ω ∈ s <;> by_cases k : ω ∈ t <;> simp [hit,h,k]

lemma hit_int {s : Set Ω} (hs : MeasurableSet s) : Integrable (hit s) μ :=
  (integrable_const (1 : ℝ)).indicator hs

omit [IsFiniteMeasure μ] in
lemma hit_prob {s : Set Ω} (hs : MeasurableSet s) :
    (∫ ω, hit s ω ∂μ) = μ.real s := integral_indicator_one hs

section Increasing
variable [Preorder Ω]

def Rising (s : Set Ω) := ∀ ⦃x y : Ω⦄, x ≤ y → x ∈ s → y ∈ s

omit [MeasurableSpace Ω] in
lemma Rising.inter {s t : Set Ω} (hs : Rising s) (ht : Rising t) : Rising (s ∩ t) :=
  fun _ _ h hk => ⟨hs h hk.1, ht h hk.2⟩

omit [MeasurableSpace Ω] in
lemma Rising.mono {s : Set Ω} (hs : Rising s) : Monotone (hit s) := by
  intro x y hxy
  by_cases hx : x ∈ s
  · rw [hit_mem hx, hit_mem (hs hxy hx)]
  rw [hit_out hx]
  exact hit_pos s y

theorem PosAssoc.events (h : PosAssoc μ) {A B : Set Ω}
    (mA : MeasurableSet A) (mB : MeasurableSet B) (hA : Rising A) (hB : Rising B) :
    μ.real A * μ.real B ≤ μ.real (A ∩ B) := by
  have hm : Integrable (hit A * hit B) μ := by rw [hit_mul]; exact hit_int (mA.inter mB)
  have hp := sub_nonneg.mp (h _ _ hA.mono hB.mono (hit_int mA) (hit_int mB) hm)
  change (∫ ω, hit A ω ∂μ) * (∫ ω, hit B ω ∂μ) ≤ ∫ ω, (hit A * hit B) ω ∂μ at hp
  rwa [hit_mul, hit_prob mA, hit_prob mB, hit_prob (mA.inter mB)] at hp

/-- §6.1: two increasing circuit events turn a connection event into
an integrable lower bound for the loaded cluster mass. -/
theorem PosAssoc.augment (h : PosAssoc μ) {A B X : Set Ω}
    (mA : MeasurableSet A) (mB : MeasurableSet B) (mX : MeasurableSet X)
    (hA : Rising A) (hB : Rising B) (hX : Rising X)
    {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (pa : d ≤ μ.real A) (pb : d ≤ μ.real B)
    {w : Ω → ℝ} (hw : Integrable w μ) (nw : 0 ≤ w)
    (hwc : ∀ ω ∈ X ∩ A ∩ B, c ≤ w ω) :
    c * d^2 * μ.real X ≤ ∫ ω, w ω ∂μ := by
  have h1 : μ.real X * d ≤ μ.real (X ∩ A) :=
    (mul_le_mul_of_nonneg_left pa measureReal_nonneg).trans (h.events mX mA hX hA)
  have h2 : μ.real X * d * d ≤ μ.real (X ∩ A ∩ B) :=
    (mul_le_mul h1 pb hd measureReal_nonneg).trans
      (h.events (mX.inter mA) mB (hX.inter hA) hB)
  have h3 := (mX.inter mA).inter mB
  calc
    _ = c * (μ.real X * d * d) := by ring
    _ ≤ c * μ.real (X ∩ A ∩ B) := mul_le_mul_of_nonneg_left h2 hc
    _ = ∫ ω, c * hit (X ∩ A ∩ B) ω ∂μ := by rw [integral_const_mul, hit_prob h3]
    _ ≤ _ := by
      apply integral_mono ((hit_int h3).const_mul c) hw
      intro ω
      by_cases hx : ω ∈ X ∩ A ∩ B
      · simpa [hit_mem hx] using hwc ω hx
      simp only [hit_out hx, mul_zero]
      exact nw ω

end Increasing

/-- Exact number of selected cells, in real units. -/
def hits (s : Finset ι) (u : ι → Set Ω) (ω : Ω) : ℝ := ∑ i ∈ s, hit (u i) ω

omit [MeasurableSpace Ω] in
lemma hits_count (s : Finset ι) (u : ι → Set Ω) (ω : Ω)
    [DecidablePred fun i => ω ∈ u i] :
    hits s u ω = (s.filter (fun i => ω ∈ u i)).card := by
  simp only [hits, hit, Set.indicator_apply, Pi.one_apply, sum_boole]

/-- §6.2: a path hitting r cells spends at least r² ordered pairs.
No measurability of the choice of that path or of u is needed. -/
theorem pair_budget (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    (u : ι → Set Ω) (X : ι → ι → Set Ω) (A : Set Ω)
    (mA : MeasurableSet A) (mX : ∀ i ∈ s, ∀ j ∈ s, MeasurableSet (X i j))
    {r : ℝ} (hr : 0 ≤ r) (hl : ∀ ω ∈ A, r ≤ hits s u ω)
    (hx : ∀ ω ∈ A, ∀ i ∈ s, ∀ j ∈ s, ω ∈ u i → ω ∈ u j → ω ∈ X i j) :
    r^2 * μ.real A ≤ ∑ i ∈ s, ∑ j ∈ s, μ.real (X i j) := by
  have hi (i) (h : i ∈ s) : Integrable (fun ω => ∑ j ∈ s, hit (X i j) ω) μ :=
    integrable_finsetSum s (fun j hj => hit_int (mX i h j hj))
  calc
    _ = ∫ ω, r^2 * hit A ω ∂μ := by rw [integral_const_mul, hit_prob mA]
    _ ≤ ∫ ω, ∑ i ∈ s, ∑ j ∈ s, hit (X i j) ω ∂μ := by
      apply integral_mono ((hit_int mA).const_mul _) (integrable_finsetSum s hi)
      intro ω
      by_cases ha : ω ∈ A
      · simp only [hit_mem ha, mul_one]
        apply (pow_le_pow_left₀ hr (hl ω ha) 2).trans
        rw [hits, sq, sum_mul]
        apply sum_le_sum
        intro i hi'
        rw [mul_sum]
        apply sum_le_sum
        intro j hj
        by_cases hu : ω ∈ u i
        · by_cases hv : ω ∈ u j
          · simp only [hit_mem hu, hit_mem hv, hit_mem (hx ω ha i hi' j hj hu hv), mul_one, le_refl]
          rw [hit_out hv, mul_zero]
          exact hit_pos _ _
        rw [hit_out hu, zero_mul]
        exact hit_pos _ _
      simp only [hit_out ha, mul_zero]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hit_pos _ _
    _ = _ := by
      rw [integral_finsetSum _ hi]
      refine sum_congr rfl fun i hi' => ?_
      rw [integral_finsetSum s (fun j hj => hit_int (μ := μ) (mX i hi' j hj))]
      exact sum_congr rfl fun j hj => hit_prob (mX i hi' j hj)

end Debye

