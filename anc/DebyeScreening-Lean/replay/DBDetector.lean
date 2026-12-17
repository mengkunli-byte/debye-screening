import DBPlateauLimit

/-!
# The variance bound used to suppress a globally wrong label

We only need the two susceptibility consequences for one coarse mean and
the sum of a family of means. The variance for the nonlinear detector is
then a conclusion, by association, not an extra hypothesis.
-/
noncomputable section
open Finset MeasureTheory
namespace Debye.Cross

def detector (T x : ℝ) := min 1 (max 0 (|x|-2*T))

lemma detector_nn (T x : ℝ) : 0 ≤ detector T x := le_min zero_le_one (le_max_left _ _)
lemma detector_le (T x : ℝ) : detector T x ≤ 1 := min_le_left _ _
lemma detector_on {T x : ℝ} (hT : 1 ≤ 2*T) (hx : 4*T ≤ |x|) :
    1 ≤ detector T x := le_min le_rfl (le_trans (by linarith : 1 ≤ |x|-2*T) (le_max_right _ _))

lemma detector_sq {T : ℝ} (hT : 1 ≤ 2*T) (x : ℝ) : detector T x ≤ x*x := by
  rcases le_total |x| (2*T) with h|h
  · simp only [detector,max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one]
    exact mul_self_nonneg _
  · have hh := pow_le_pow_left₀ zero_le_one (hT.trans h) 2
    rw [sq_abs,one_pow,sq] at hh
    exact (detector_le _ _).trans hh

lemma detector_lip (T x y : ℝ) : detector T x - detector T y ≤ |x-y| := by
  have hh := max_sub_max_le_max 0 (|x|-2*T) 0 (|y|-2*T)
  have hn := abs_nonneg (x-y)
  have hm : max 0 (|x|-2*T) - max 0 (|y|-2*T) ≤ |x-y| := by
    apply hh.trans
    exact max_le (by linarith) (by linarith [(abs_le.mp (abs_abs_sub_abs_le x y)).2])
  unfold detector
  simp only [min_def]
  split <;> split <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma centered {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Integrable (fun ω => (X ω-∫ a, X a ∂μ)^2) μ ∧
      (∫ ω, (X ω-∫ a, X a ∂μ)^2 ∂μ) = covar μ X X := by
  let c := ∫ a, X a ∂μ
  have hi := hX.sub (memLp_const c)
  constructor
  · simp only [sq]
    exact hi.integrable_mul hi
  · have iX : Integrable X μ := hX.integrable (by norm_num)
    have iXX : Integrable (fun x => X x * X x) μ := hX.integrable_mul hX
    have hm : ∀ x, (X x-c)^2 = X x*X x-2*c*X x+c*c := fun _ => by ring
    change (∫ x, (X x-c)^2 ∂μ) = _
    simp_rw [hm]
    rw [integral_add (f:=fun x => X x * X x - 2*c*X x) (iXX.sub (iX.const_mul (2*c))) (integrable_const _),
      integral_sub iXX (iX.const_mul (2*c)), integral_const_mul,integral_const]
    simp [covar,c]
    ring

variable {n : ℕ} {M : Ω → Cell → ℝ} {T V : ℝ}

lemma total_meas (n : ℕ) (T : ℝ) {M : Ω → Cell → ℝ}
    (hm : ∀ x ∈ square n, Measurable (fun ω => M ω x)) :
    Measurable (fun ω => total n (detector T) (M ω)) := by
  unfold total
  apply Finset.measurable_sum
  intro i hi
  exact measurable_const.min (measurable_const.max ((continuous_abs.measurable.comp (hm i hi)).sub measurable_const))

lemma total_lp (n : ℕ) (T : ℝ) {M : Ω → Cell → ℝ}
    (hm : ∀ x ∈ square n, Measurable (fun ω => M ω x)) :
    MemLp (fun ω => total n (detector T) (M ω)) 2 μ := by
  apply MemLp.of_bound (total_meas n T hm).aestronglyMeasurable (mass n)
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ total n (detector T) (M ω) from
    sum_nonneg fun _ _ => detector_nn _ _)]
  exact (sum_le_sum (s:=square n) (f:=fun x => detector T (M ω x))
    (g:=fun _ => (1:ℝ)) fun _ _ => detector_le _ _).trans (by simp [mass])

lemma total_average (hT : 1 ≤ 2*T)
    (hm : ∀ x ∈ square n, Measurable (fun ω => M ω x))
    (hl : ∀ x ∈ square n, MemLp (fun ω => M ω x) 2 μ)
    (hu : ∀ x ∈ square n, (∫ ω, M ω x * M ω x ∂μ) ≤ 1/4) :
    (∫ ω, total n (detector T) (M ω) ∂μ) ≤ mass n/4 := by
  have hi (i) (h : i ∈ square n) : Integrable (fun ω => M ω i * M ω i) μ :=
    (hl i h).integrable_mul (hl i h)
  calc
    _ ≤ ∫ ω, ∑ i ∈ square n, M ω i*M ω i ∂μ :=
      integral_mono ((total_lp n T hm).integrable (by norm_num)) (integrable_finsetSum _ hi)
        (fun ω => sum_le_sum fun _ _ => detector_sq hT _)
    _ = ∑ i ∈ square n, ∫ ω, M ω i*M ω i ∂μ := integral_finsetSum _ hi
    _ ≤ ∑ _i ∈ square n, (1/4:ℝ) := sum_le_sum hu
    _ = _ := by rw [sum_const,nsmul_eq_mul,mass]; ring

variable [Preorder Ω]

lemma total_newman (h : PosAssoc μ)
    (hm : ∀ x ∈ square n, Measurable (fun ω => M ω x))
    (hl : ∀ x ∈ square n, MemLp (fun ω => M ω x) 2 μ)
    (ho : ∀ x ∈ square n, Monotone (fun ω => M ω x)) (T : ℝ) :
    covar μ (fun ω => total n (detector T) (M ω)) (fun ω => total n (detector T) (M ω)) ≤
      ∫ ω, (∑ i ∈ square n, M ω i)^2 ∂μ := by
  let X := fun ω => total n (detector T) (M ω)
  let U := fun ω => ∑ i ∈ square n, M ω i
  have hX : MemLp X 2 μ := total_lp n T hm
  have hU : MemLp U 2 μ := memLp_finsetSum _ hl
  have hplus : Monotone (U+X) := by
    intro ω ξ hω
    simp only [U,X,total,Pi.add_apply,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have he := detector_lip T (M ω i) (M ξ i)
    rw [abs_of_nonpos (sub_nonpos.mpr (ho i hi hω))] at he
    linarith
  have hminus : Monotone (U-X) := by
    intro ω ξ hω
    simp only [U,X,total,Pi.sub_apply,← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have he := detector_lip T (M ξ i) (M ω i)
    rw [abs_of_nonneg (sub_nonneg.mpr (ho i hi hω))] at he
    linarith
  apply (le_abs_self _).trans
  apply (h.envelope hU hU hX hX hplus hminus hplus hminus).trans
  simp only [covar,sq,U]
  exact sub_le_self _ (mul_self_nonneg _)

theorem plateau_from_chi (h : PosAssoc μ) {p : ℝ} {B : Ω → Finset Cell}
    {K : Ω → Cell → ℤ} (hp : Sparse μ B p) (hr : Rate p)
    (hn : 0 < n) (hE : ∀ ω, B ω ⊆ square n)
    (hc : ∀ ω, Calibrated n (B ω) T (M ω) (K ω)) (hT : 1 ≤ 2*T)
    (hm : ∀ x ∈ square n, Measurable (fun ω => M ω x))
    (hl : ∀ x ∈ square n, MemLp (fun ω => M ω x) 2 μ)
    (ho : ∀ x ∈ square n, Monotone (fun ω => M ω x))
    (hu : ∀ x ∈ square n, (∫ ω, M ω x * M ω x ∂μ) ≤ 1/4)
    (hv : (∫ ω, (∑ i ∈ square n, M ω i)^2 ∂μ) ≤ V*mass n)
    {A : Set Ω} {x : Cell} {D : ℝ} (ha : ∀ ω ∈ A, Passage n (B ω) (K ω) x D) :
    μ.real A ≤ Real.exp (-D) + Real.exp (-(n:ℝ)/8) + 16*V/mass n := by
  have hX := centered (μ:=μ) (total_lp n T hm)
  exact no_plateau hp hr hn hE hc (detector_nn T) (fun _ => detector_on hT)
    (total_average hT hm hl hu) (measurableSet_le measurable_const (total_meas n T hm))
    hX.1 (hX.2.le.trans ((total_newman h hm hl ho T).trans hv)) ha

end Debye.Cross
