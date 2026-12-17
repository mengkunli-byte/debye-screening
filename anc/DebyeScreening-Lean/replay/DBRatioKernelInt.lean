import DBRatioKernel
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
/-! The test-matrix definition of positivity implies nonnegative integrals,
including sigma-finite measures on countable families of affine fibres. -/
open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal

namespace Debye.KernelPSD
variable {Ω : Type*} [MeasurableSpace Ω] {K : Ω → Ω → ℝ}

private lemma comp_int {Y : Type*} [MeasurableSpace Y] {μ : Measure Ω} {ν : Measure Y}
    {f : Ω → Y} {g : Y → ℝ} (hf : MeasurePreserving f μ ν) (hg : Integrable g ν) :
    Integrable (g ∘ f) μ ∧ (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact ⟨(integrable_map_measure hg.aestronglyMeasurable hf.measurable.aemeasurable).mp hg,
    (integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable).symm⟩

theorem prob (h : KernelPSD K) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hi : Integrable (Function.uncurry K) (μ.prod μ))
    (hd : Integrable (fun x => K x x) μ) :
    0 ≤ ∫ z, Function.uncurry K z ∂μ.prod μ := by
  let D := ∫ x, K x x ∂μ
  let I := ∫ z, Function.uncurry K z ∂μ.prod μ
  have test (n : ℕ) : 0 ≤ (n : ℝ) * ((n : ℝ) * I + (D - I)) := by
    let ν := Measure.pi (fun _ : Fin n => μ)
    have heval (i : Fin n) : MeasurePreserving (fun x : Fin n → Ω => x i) ν μ :=
      measurePreserving_eval (fun _ : Fin n => μ) i
    have hind : iIndepFun (fun i (x : Fin n → Ω) => x i) ν :=
      iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => id) (fun _ => aemeasurable_id)
    have step (i j : Fin n) : Integrable (fun x => K (x i) (x j)) ν ∧
        (∫ x, K (x i) (x j) ∂ν) = I + if i = j then D - I else 0 := by
      by_cases e : i = j
      · subst j
        simp only [↓reduceIte, add_sub_cancel]
        exact comp_int (heval i) hd
      · simp only [e, ↓reduceIte, add_zero]
        have hp : MeasurePreserving (fun x : Fin n → Ω => (x i, x j)) ν (μ.prod μ) := by
          refine ⟨(heval i).measurable.prodMk (heval j).measurable, ?_⟩
          rw [IndepFun.map_prod_eq_prod_map_map (heval i).measurable.aemeasurable
            (heval j).measurable.aemeasurable (hind.indepFun e), (heval i).map_eq,
            (heval j).map_eq]
        exact comp_int hp hi
    have hs : 0 ≤ ∫ x, ∑ i, ∑ j, K (x i) (x j) ∂ν := by
      apply integral_nonneg
      intro x; simpa using h n x (fun _ => 1)
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (step i j).1] at hs
    simp_rw [integral_finsetSum _ (fun j _ => (step _ j).1), (step _ _).2,
      Finset.sum_add_distrib] at hs
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_add] using hs
  change 0 ≤ I
  by_contra! hneg
  obtain ⟨n, hn⟩ := exists_nat_gt (D / -I)
  have h' := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hn
  have : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hit := nonneg_of_mul_nonneg_right (test (n+1)) this
  push_cast at hit
  linarith

theorem finite (h : KernelPSD K) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hi : Integrable (Function.uncurry K) (μ.prod μ))
    (hd : Integrable (fun x => K x x) μ) :
    0 ≤ ∫ z, Function.uncurry K z ∂μ.prod μ := by
  by_cases he : μ = 0
  · simp [he]
  have hu : μ Set.univ ≠ 0 := by simpa using he
  let c := (μ Set.univ)⁻¹
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.mpr hu
  have hp : 0 < c.toReal := ENNReal.toReal_pos
    (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _)) hc
  have hν : IsProbabilityMeasure (c • μ) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hu (measure_ne_top μ _)
  have hi' : Integrable (Function.uncurry K) ((c • μ).prod (c • μ)) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right]
    exact (hi.smul_measure hc).smul_measure hc
  have hs := h.prob (c • μ) hi' (hd.smul_measure hc)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_measure,
    integral_smul_measure, smul_eq_mul, smul_eq_mul] at hs
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hs hp) hp

theorem integral (h : KernelPSD K) (μ : Measure Ω) [SigmaFinite μ]
    (hm : Measurable (Function.uncurry K)) (hi : Integrable (Function.uncurry K) (μ.prod μ)) :
    0 ≤ ∫ z, Function.uncurry K z ∂μ.prod μ := by
  have hd : Measurable (fun x => K x x) := hm.comp (measurable_id.prodMk measurable_id)
  let S (n : ℕ) := spanningSets μ n ∩ {x | ‖K x x‖ ≤ (n : ℝ)}
  have hs (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_spanningSets μ n).inter (measurableSet_le hd.norm measurable_const)
  have hf (n : ℕ) : μ (S n) < ∞ := lt_of_le_of_lt
    (measure_mono Set.inter_subset_left) (measure_spanningSets_lt_top μ n)
  have mono : Monotone S := by
    intro n m e x hx
    exact ⟨monotone_spanningSets μ e hx.1, (show ‖K x x‖ ≤ (n : ℝ) from hx.2).trans (Nat.cast_le.mpr e)⟩
  have hu (x : Ω) : ∃ n, x ∈ S n := by
    obtain ⟨m, hx⟩ := Set.mem_iUnion.mp
      (show x ∈ ⋃ i, spanningSets μ i by rw [iUnion_spanningSets]; trivial)
    obtain ⟨n, en⟩ := exists_nat_gt ‖K x x‖
    exact ⟨max m n, monotone_spanningSets μ (le_max_left _ _) hx,
      en.le.trans (Nat.cast_le.mpr (le_max_right _ _))⟩
  let R (n : ℕ) := S n ×ˢ S n
  have hR : (⋃ n, R n) = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨x,y⟩
    obtain ⟨m,hx⟩ := hu x
    obtain ⟨n,hy⟩ := hu y
    exact Set.mem_iUnion.mpr ⟨max m n, mono (le_max_left _ _) hx, mono (le_max_right _ _) hy⟩
  have lim := tendsto_setIntegral_of_monotone (s := R) (fun n => (hs n).prod (hs n))
    (fun _ _ e => Set.prod_mono (mono e) (mono e)) hi.integrableOn
  rw [hR, setIntegral_univ] at lim
  refine ge_of_tendsto' lim (fun n => ?_)
  have : IsFiniteMeasure (μ.restrict (S n)) := ⟨by rw [Measure.restrict_apply_univ]; exact hf n⟩
  have bd : Integrable (fun x => K x x) (μ.restrict (S n)) := by
    apply (integrable_const (μ := μ.restrict (S n)) (n : ℝ)).mono' hd.aestronglyMeasurable
    exact (ae_restrict_mem (hs n)).mono (fun _ hx => hx.2)
  change 0 ≤ ∫ z in S n ×ˢ S n, Function.uncurry K z ∂μ.prod μ
  rw [← Measure.prod_restrict]
  apply h.finite _ _ bd
  rw [Measure.prod_restrict]
  exact hi.restrict

end Debye.KernelPSD
