import DBRatioESEval
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Soft radial comparison implies exact Dirac conditioning
The visible field `u` stays at its original scale; only the coordinates
being pinned are rescaled.  Positivity and convergence hold for every
stratum, including the empty pin set. -/
open MeasureTheory Finset Filter Topology
open scoped Classical
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (I : ι → Prop)

def nearZero (t : ℝ) (x : ι → ℝ) :=
  Real.exp (-(t⁻¹)^2 * ∑ k : {k // ¬I k}, (max (x k) 0)^2)

lemma near_zero_cont (t) : Continuous (nearZero I t) := by
  unfold nearZero
  fun_prop

lemma near_zero_le (t) (x : ι → ℝ) : |nearZero I t x| ≤ 1 := by
  rw [nearZero,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

lemma near_zero_anti (t) : Antitone (nearZero I t) := by
  intro x y h
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (sum_le_sum fun k _ =>
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (h _) le_rfl) 2)
    (neg_nonpos.mpr (sq_nonneg _))

lemma near_zero_scale {t : ℝ} (ht : t ≠ 0) (u : InPatch I) (z : Exterior I) :
    nearZero I t |join I u (t • z)| = Real.exp (-1 * sqnorm z) := by
  unfold nearZero sqnorm
  rw [Finset.mul_sum,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  change -(t⁻¹)^2 * max |join I u (t • z) k| 0 ^ 2 = _
  rw [max_eq_left (abs_nonneg (join I u (t • z) k)),sq_abs,join_at,
    dite_eq_right k.property, Pi.smul_apply,smul_eq_mul]
  field_simp

omit [Fintype ι] in
lemma join_pair_cont : Continuous (fun p : InPatch I × Exterior I => join I p.1 p.2) := by
  apply continuous_pi
  intro k
  simp only [join_at]
  split <;> fun_prop

theorem collapse_free (W : (ι → ℝ) → ℝ) (hc : Continuous W) (hi : Integrable W)
    (hdom : ∃ m : InPatch I → ℝ, Integrable m ∧ ∀ u z, |W (join I u z)| ≤ m u)
    (hW : ∀ L : (ι → ℝ) → ℝ, Measurable L → (∀ x,|L x| ≤ 1) → Antitone L →
      (∫ x,W x * L |x|) ≤ 0) :
    (∫ u,W (join I u 0)) ≤ 0 := by
  obtain ⟨m,hm,hb⟩ := hdom
  let g (z : Exterior I) := Real.exp (-1 * sqnorm z)
  have gi : Integrable g := integrable_radial one_pos
  have gp (z : Exterior I) : 0 < g z := Real.exp_pos _
  have gz : 0 < ∫ z,g z := by
    apply (integral_pos_iff_support_of_nonneg (fun z => (gp z).le) gi).mpr
    rw [show Function.support g = Set.univ from Set.eq_univ_of_forall (fun z => (gp z).ne')]
    exact Measure.measure_univ_pos.mpr (NeZero.ne volume)
  let F (t : ℝ) (p : InPatch I × Exterior I) := W (join I p.1 (t • p.2)) * g p.2
  have Fc (t : ℝ) : Continuous (F t) := by
    apply Continuous.mul
    · exact hc.comp ((join_pair_cont I).comp (continuous_fst.prodMk
        ((continuous_const (y:=t)).smul continuous_snd)))
    · unfold g sqnorm
      fun_prop
  have Fb (t : ℝ) (p : InPatch I × Exterior I) : ‖F t p‖ ≤ m p.1 * g p.2 := by
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (gp _)]
    exact mul_le_mul_of_nonneg_right (hb _ _) (gp _).le
  have Ji : Integrable (fun p : InPatch I × Exterior I => m p.1 * g p.2) :=
    hm.mul_prod gi
  have Fi (t : ℝ) : Integrable (F t) :=
    Ji.mono' (Fc t).aestronglyMeasurable (ae_of_all _ (Fb t))
  have hu (t : ℝ) (ht : t ≠ 0) : (∫ p,F t p) ≤ 0 := by
    let G (x : ι → ℝ) := W x * nearZero I t |x|
    have H := hW _ (near_zero_cont I t).measurable (near_zero_le I t) (near_zero_anti I t)
    have hiG : Integrable G := bounded_product hi
      (show Measurable (fun x : ι → ℝ => nearZero I t |x|) from
        (near_zero_cont I t).measurable.comp <| Measurable.of_eval fun k =>
          continuous_abs.measurable.comp (measurable_pi_apply k))
      (fun _ => near_zero_le I t _)
    change (∫ x,G x) ≤ 0 at H
    rw [split_integral I G hiG] at H
    change (∫ p,F t p ∂volume.prod volume) ≤ 0
    rw [integral_prod_symm (F t) (Fi t)]
    have he (z : Exterior I) (u : InPatch I) : F t (u,z) = G (join I u (t • z)) := by
      simp only [F,G,near_zero_scale I ht,g]
    simp_rw [he]
    rw [Measure.integral_comp_smul volume (fun z => ∫ u,G (join I u z)) t, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) H
  let t (n : ℕ) := ((n:ℝ)+1)⁻¹
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n => one_div _)
  have htF (p : InPatch I × Exterior I) : Continuous (fun s : ℝ => F s p) :=
    (hc.comp ((join_pair_cont I).comp (continuous_const.prodMk
      (continuous_id.smul continuous_const)))).mul continuous_const
  have htI := tendsto_integral_of_dominated_convergence (F:=fun n => F (t n)) (f:=F 0)
    (fun p => m p.1 * g p.2) (fun n => (Fc _).aestronglyMeasurable)
    Ji (fun n => ae_of_all _ (Fb _)) (ae_of_all _ fun p =>
      ((htF p).tendsto _).comp ht)
  have h0 := le_of_tendsto' htI (fun n => hu (t n) (by unfold t; positivity))
  change (∫ p,F 0 p ∂volume.prod volume) ≤ 0 at h0
  rw [integral_prod_symm _ (Fi 0)] at h0
  simp only [F, zero_smul,integral_mul_const,integral_const_mul] at h0
  exact nonpos_of_mul_nonpos_left h0 gz

end Debye.RealBox
