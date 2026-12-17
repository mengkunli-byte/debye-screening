import DBIsoNormal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A jointly measurable representative for the isonormal process

The extension theorem initially gives only measurable coordinates. We
modify the process using a fixed countable dense set. For each fixed
vector, a geometric L² approximation identifies the modification with
the original coordinate almost surely. No continuity of the sample paths
is being assumed. -/
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
namespace Debye.Iso

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ : Measure (H → ℝ)} [IsProbabilityMeasure μ]

lemma White.increment_law (hw : White μ) (x y : H) :
    μ.map (fun ω => ω x - ω y) = gaussianReal 0 ⟨‖x-y‖ ^ 2,sq_nonneg _⟩ := by
  let v : NNReal := ⟨‖x-y‖^2,sq_nonneg _⟩
  change _ = gaussianReal 0 v
  have hm : Measurable (fun ω : H → ℝ => ω x - ω y) := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ:=μ) hm.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun ?_
  funext t
  have hu := hw Bool (fun i => if i then x else y) (fun i => if i then t else -t)
  simp only [Fintype.sum_bool,↓reduceIte, Bool.false_eq_true,neg_mul,neg_smul,
    ← sub_eq_add_neg,← mul_sub,← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hu
  rw [charFun_apply,integral_map (by fun_prop) (by fun_prop),charFun_gaussianReal]
  convert hu using 1
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [phase,mul_comm]
  · rw [show (v:ℝ) = ‖x-y‖^2 from rfl]
    simp
    ring_nf

lemma White.increment (hw : White μ) (x y : H) :
    Integrable (fun ω => (ω x - ω y)^2) μ ∧ (∫ ω, (ω x - ω y)^2 ∂μ) = ‖x-y‖^2 := by
  let v : NNReal := ⟨‖x-y‖^2,sq_nonneg _⟩
  have hv := variance_fun_id_gaussianReal (μ:=0) (v:=v)
  rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at hv
  simp only [sub_zero] at hv
  have hi : Integrable (fun z => z^2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have he := hw.increment_law x y
  change _ = gaussianReal 0 v at he
  rw [← he] at hi hv
  rw [integrable_map_measure (by fun_prop) (by fun_prop)] at hi
  rw [integral_map (by fun_prop) (by fun_prop)] at hv
  exact ⟨hi,hv⟩

lemma White.approx_ae (hw : White μ) (x : H) (a : ℕ → H)
    (ha : ∀ n, dist x (a n) < (1/2:ℝ)^n) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ω (a n)) atTop (𝓝 (ω x)) := by
  let F (n : ℕ) (ω : H → ℝ) := (ω x - ω (a n))^2
  have hn (n : ℕ) : 0 ≤ᵐ[μ] F n := Eventually.of_forall fun _ => sq_nonneg _
  have hi n := hw.increment x (a n)
  have hf : (∫⁻ ω, ∑' n, ENNReal.ofReal (F n ω) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hi n).1.aemeasurable.ennreal_ofReal)]
    apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum
      (g:=fun n => ENNReal.ofReal (((1/2:ℝ)^2)^n)) (fun n => ?_)) ?_
    · rw [← ofReal_integral_eq_lintegral_ofReal (hi n).1 (hn n),(hi n).2]
      apply ENNReal.ofReal_le_ofReal
      rw [← dist_eq_norm,← pow_mul, Nat.mul_comm,pow_mul]
      exact pow_le_pow_left₀ dist_nonneg (ha n).le _
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (by unfold F; fun_prop) hf] with ω hω
  have ht : Tendsto (fun n => (ω x-ω (a n))^2) atTop (𝓝 0) := by
    have he := (ENNReal.summable_toReal hω.ne).tendsto_atTop_zero
    simpa only [F,ENNReal.toReal_ofReal (sq_nonneg _)] using he
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Real.dist_eq,abs_sub_comm,Real.sqrt_sq_eq_abs] using ht.sqrt

theorem White.joint [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (hw : White μ) :
    ∃ F : (H → ℝ) × H → ℝ, Measurable F ∧ ∀ x : H, ∀ᵐ ω ∂μ, F (ω,x) = ω x := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq H
  have hu (n : ℕ) (x : H) : ∃ i, dist x (d i) < (1/2:ℝ)^n :=
    hd.exists_dist_lt x (by positivity)
  let k (n : ℕ) (x : H) := Nat.find (hu n x)
  have hk (n : ℕ) : Measurable (k n) := measurable_find (hu n)
    (fun i => measurableSet_lt (measurable_id.dist measurable_const) measurable_const)
  let f (n : ℕ) (z : (H → ℝ) × H) := z.1 (d (k n z.2))
  have hm (n : ℕ) : Measurable (f n) := by
    have he : Measurable (fun y : (H → ℝ) × ℕ => y.1 (d y.2)) :=
      measurable_from_prod_countable_left (fun i => measurable_pi_apply (d i))
    exact he.comp (measurable_fst.prodMk ((hk n).comp measurable_snd))
  refine ⟨_, Measurable.liminf hm, fun x => ?_⟩
  filter_upwards [hw.approx_ae x (fun n => d (k n x)) (fun n => Nat.find_spec (hu n x))]
    with ω hω
  exact hω.liminf_eq

end Debye.Iso
