import DBLogPolar

/-! Two endpoint collars are the only error in the polar pairing with
the truncated logarithm. All estimates are uniform in the outer radius. -/
open MeasureTheory Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Debye.Radial

variable {a b δ M : ℝ}

lemma collar {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hδ : 0 < δ) (hab : a+δ ≤ b-δ) (hM : ∀ r ∈ Icc a b, |f r| ≤ M)
    (hm : ∀ r ∈ Icc (a+δ) (b-δ), f r = 0) :
    |∫ r in a..b, f r| ≤ 2*δ*M := by
  have hint : ∀ x y, x ≤ y → a ≤ x → y ≤ b → IntervalIntegrable f volume x y := by
    intro x y hxy hx hy
    exact (hf.mono <| Icc_subset_Icc hx hy).intervalIntegrable_of_Icc hxy
  have h₁ := hint a (a+δ) (by linarith) le_rfl (by linarith)
  have h₂ := hint (a+δ) (b-δ) hab (by linarith) (by linarith)
  have h₃ := hint (b-δ) b (by linarith) (by linarith) le_rfl
  have hm' : (∫ r in (a+δ)..(b-δ), f r) = 0 := by
    rw [intervalIntegral.integral_congr (g:=fun _ => 0) (by
      rw [uIcc_of_le hab]
      exact fun r hr => hm r hr),intervalIntegral.integral_zero]
  have hh : ∀ x y, x ≤ y → a ≤ x → y ≤ b →
      |∫ r in x..y, f r| ≤ M * (y - x) := by
    intro x y hxy hx hy
    rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hxy)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [uIoc_of_le hxy] at hr
    exact hM r ⟨hx.trans hr.1.le,hr.2.trans hy⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ (h₂.trans h₃),
    ← intervalIntegral.integral_add_adjacent_intervals h₂ h₃, hm', zero_add]
  exact (abs_add_le _ _).trans (by
    linarith [hh a (a+δ) (by linarith) le_rfl (by linarith),
      hh (b-δ) b (by linarith) (by linarith) le_rfl])

lemma ray_bound (v : Test) : ∃ M : ℝ, ∀ y θ,
    |fderiv ℝ v.1 y (dir θ)| ≤ M := by
  obtain ⟨M,hM⟩ := (v.2.2.fderiv ℝ).exists_bound_of_continuous
    (v.2.1.continuous_fderiv (by simp))
  refine ⟨M,fun y θ => ?_⟩
  have hd : ‖dir θ‖ ≤ 1 := by
    rw [dir, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ v.1 y).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hd).trans (hM y))

lemma pot_bound (x : Plane) (ha : 0 < a) (hδ : 0 < δ) (b : ℝ) (y : Plane) (θ : ℝ) :
    |fderiv ℝ (pot x a b δ) y (dir θ)| ≤ 2/a := by
  by_cases hy : y=x
  · subst y
    have he : pot x a b δ =ᶠ[𝓝 x] fun _ => profile a b δ a := by
      have hx : sep x x < a := by simpa [sep]
      filter_upwards [(sep_cont x).continuousAt.eventually (gt_mem_nhds hx)] with z hz
      exact profile_left ha hδ (le_of_lt hz)
    rw [he.fderiv_eq]
    simp
    positivity
  have h : 0 < sep y x := (dist_pos.mpr hy).trans_le (sep_ge _ _)
  have hs : slope a b δ (sep y x) ≤ 1/a := by
    by_cases hc : sep y x ≤ a
    · rw [slope_left hδ hc]; positivity
    · exact (div_le_div_of_nonneg_right (gate_le _ _ _ _) h.le).trans
        (one_div_le_one_div_of_le ha (le_of_not_ge hc))
  rw [pot_deriv ha hδ b hy,abs_mul,abs_neg,abs_of_nonneg (slope_nonneg ha hδ _ _)]
  have hx₁ : |y.1-x.1| ≤ sep y x :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hx₂ : |y.2-x.2| ≤ sep y x :=
    Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  rw [show 2/a = 1/a * 2 by ring]
  gcongr
  rw [abs_div,abs_of_pos h,div_le_iff₀ h]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,dir]
  exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))).trans (by linarith)

lemma avg_perturb (x : Plane) (r : ℝ) (v w : Plane → ℝ)
    (hv : Continuous v) (hw : Continuous w)
    (h : ∀ θ, |v (pt x r θ) - w (pt x r θ)| ≤ M) :
    |mean x r v - mean x r w| ≤ M := by
  have hp : Continuous (pt x r) := by unfold pt; fun_prop
  apply le_of_mul_le_mul_left _ (show 0 < 2*Real.pi by positivity)
  erw [← abs_of_pos (show 0 < 2*Real.pi by positivity),← abs_mul, mul_sub,
    mean_eq,mean_eq, ← intervalIntegral.integral_sub
      ((hv.comp hp).intervalIntegrable _ _) ((hw.comp hp).intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun θ _ => h θ)).trans
    (by rw [abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi - -Real.pi), abs_of_pos (show 0 < 2 * Real.pi by positivity)]; exact le_of_eq (by ring))

lemma pair_error (x : Plane) (v : Test) (ha : 0 < a) (hδ : 0 < δ)
    (hab : a+δ ≤ b-δ) (hM : ∀ y θ, |fderiv ℝ v.1 y (dir θ)| ≤ M) :
    |pair (pot x a b δ) v.1 - 2*Real.pi * (mean x a v.1 - mean x b v.1)| ≤
      4*Real.pi*M*δ := by
  let f : ℝ → ℝ → ℝ := fun θ r => -gate a b δ r * ray x v.1 r θ
  have hfc : Continuous (Function.uncurry f) :=
    (((gate_smooth _ _ _).continuous.comp continuous_snd).neg.mul
      ((ray_cont x v).comp continuous_swap))
  have hft := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=f) hfc a b
  have ht (r : ℝ) : Continuous (fun θ => v.1 (pt x r θ)) :=
    v.2.1.continuous.comp (by unfold pt; fun_prop)
  erw [pair_integral x v ha (by linarith) hδ,mul_sub,mean_eq,mean_eq,
    ← intervalIntegral.integral_sub ((ht a).intervalIntegrable _ _) ((ht b).intervalIntegrable _ _),
    ← intervalIntegral.integral_sub (hft.intervalIntegrable _ _) (((ht a).sub (ht b)).intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=2*δ*M) ?_)
  · rw [abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi - -Real.pi)]
    exact le_of_eq (by ring)
  intro θ _
  have hct : Continuous (fun r => ray x v.1 r θ) :=
    (ray_cont x v).comp (continuous_id.prodMk continuous_const)
  have hft' : Continuous (f θ) := (gate_smooth _ _ _).continuous.neg.mul hct
  have he : (∫ r in a..b, ray x v.1 r θ) = v.1 (pt x b θ) - v.1 (pt x a θ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => ray_at x v r θ)
      (hct.intervalIntegrable _ _)
  erw [Real.norm_eq_abs,Pi.sub_apply, ← neg_sub (v.1 (pt x b θ)) (v.1 (pt x a θ)),← he,sub_neg_eq_add,
    ← intervalIntegral.integral_add (hft'.intervalIntegrable _ _) (hct.intervalIntegrable _ _)]
  apply collar (hft'.add hct).continuousOn hδ hab
  · intro r _
    dsimp [f]
    rw [show -gate a b δ r * ray x v.1 r θ + ray x v.1 r θ =
      (1-gate a b δ r) * ray x v.1 r θ by ring,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (gate_le _ _ _ _))]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (sub_le_self _ (gate_nonneg _ _ _ _))).trans (hM _ _)
  · intro r hr
    simp [f,gate_mid hδ hr.1 hr.2]

end Debye.Radial
