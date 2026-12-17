import DBMassFold

/-! The genuine massive and strip partition functions and the zero-mass
limit for unbounded non-negative periodic observations. -/
open MeasureTheory Real Finset Filter
open scoped Topology
noncomputable section
namespace Debye.Mass
open Grid Cross RealBox

variable {n : ℕ} {d a t : ℝ}
def baseZ (p : Site n) (d a t : ℝ) := (box n d a t .N).Z / stripZ p d a

lemma baseZ_pos (p : Site n) (hd : 0 < d) (a : ℝ) (ht : 0 < t) :
    0 < baseZ p d a t :=
  div_pos ((box n d a t .N).Z_pos (grounded _ _ _ _ _ hd ht.le (Or.inr ht)))
    (stripZ_strict p hd _)

theorem strip_big (p : Site n) (hd : 0 < d) (ha : 0 ≤ a) (F : Heights n → ℝ)
    (hf : Measurable F) (hp : invariant F) :
    (∫ x in strip p,(box n d a 0 .N).weight x * F x) =
      stripZ p d a * ∫ x,F x ∂freeLaw p d a := by
  let B := box n d a 0 .N
  let μ := tilt (volume.restrict (strip p)) B.weight
  have hs : 0 < stripZ p d a := stripZ_pos p hd ha
  have hμ : IsProbabilityMeasure μ :=
    tilt_prob (μ:=volume.restrict (strip p)) B.weight_nonneg (strip_int p hd ha) hs
  have hν := freeLaw_prob p hd a
  have he : μ.map F = (freeLaw p d a).map F := by
    ext s h
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [←measureReal_def,←measureReal_def,←integral_indicator_one h,←integral_indicator_one h,
      integral_map hf.aemeasurable (measurable_one.indicator h).aestronglyMeasurable,
      integral_map hf.aemeasurable (measurable_one.indicator h).aestronglyMeasurable]
    rw [show μ = tilt (volume.restrict (strip p)) B.weight from rfl,
      tilt_eval B.weight_nonneg B.weight_cont.measurable.aemeasurable,
      show (∫ x in strip p,B.weight x) = stripZ p d a from rfl,div_eq_iff hs.ne', mul_comm]
    exact strip_eval p hd ha (fun x => s.indicator (1 : ℝ → ℝ) (F x)) ((measurable_one.indicator h).comp hf)
      (fun x k => congrArg (s.indicator (1 : ℝ → ℝ)) (hp x k)) fun x => by
        by_cases hx : F x ∈ s
        · rw [Set.indicator_of_mem hx]; exact ⟨zero_le_one,le_rfl⟩
        rw [Set.indicator_of_notMem hx]; exact ⟨le_rfl,zero_le_one⟩
  have h : (∫ x,F x ∂μ) = ∫ x,F x ∂freeLaw p d a := by
    simpa only [id_eq] using
      (integral_map hf.aemeasurable (measurable_id (α:=ℝ)).aestronglyMeasurable (μ:=μ)).symm.trans
        ((congrArg (fun ρ => ∫ x : ℝ,x ∂ρ) he).trans
          (integral_map hf.aemeasurable measurable_id.aestronglyMeasurable))
  rw [show μ = tilt (volume.restrict (strip p)) B.weight from rfl,
     tilt_eval B.weight_nonneg B.weight_cont.measurable.aemeasurable] at h
  exact (div_eq_iff hs.ne').mp h |>.trans (mul_comm _ _)

lemma revenue [NeZero n] (p : Site n) (hd : 0 < d) (ha : 0 ≤ a) (ht : 0 < t)
    {F : Heights n → ℝ} (hf : Measurable F) (hp : invariant F) (hn : ∀ x,0 ≤ F x)
    (hi : Integrable F (box n d a t .N).law) :
    (∫ x,funding t x * F x ∂freeLaw p d a) =
      baseZ p d a t * ∫ x,F x ∂(box n d a t .N).law := by
  let B := box n d a t .N
  have hg : B.Grounded := grounded _ _ _ _ _ hd ht.le (Or.inr ht)
  have hss (x : Heights n) : HasSum (fun k => B.weight (x+step k)*F (x+step k))
      ((box n d a 0 .N).weight x * (funding t x * F x)) := by
    simp only [B,hp x,weight_step,funding,←mul_assoc]
    exact (((pulse_sum (show 0 < t*(n:ℝ)^2 by have hn0 := Nat.pos_of_ne_zero (NeZero.ne n); positivity) _).hasSum.mul_left _).mul_right _)
  have he := fold p (B.law_weight_int hg hi) (fun x => mul_nonneg (B.weight_pos _).le (hn x)) hss
  rw [strip_big p hd ha (fun x => funding t x * F x) ((funding_meas t).mul hf)
    (fun x k => by dsimp only;rw [funding_invariant t x k,hp x k])] at he
  rw [baseZ,RealBox.eval]
  change _ = B.Z / _ * (_ / B.Z)
  have hs := (stripZ_pos p hd ha).ne'
  have hz := (B.Z_pos hg).ne'
  rw [←he]
  field_simp

lemma revenue_one [NeZero n] (p : Site n) (hd : 0 < d) (ha : 0 ≤ a) (ht : 0 < t) :
    (∫ x,funding t x ∂freeLaw p d a) = baseZ p d a t := by
  have := (box n d a t .N).prob (grounded _ _ _ _ _ hd ht.le (Or.inr ht))
  simpa using revenue p hd ha ht (F:=fun _ => 1) measurable_const (fun _ _ => rfl)
      (fun _ => zero_le_one) (integrable_const _)

lemma funding_tendsto [NeZero n] (x : Heights n) :
    Tendsto (fun t : ℝ => funding t x / theta (t*n^2) 0) (𝓝[>] 0) (𝓝 1) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have ht : Tendsto (fun t : ℝ => t*(n:ℝ)^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const ((n:ℝ)^2)
    filter_upwards [self_mem_nhdsWithin] with t h
    change 0 < t*(n:ℝ)^2; exact mul_pos (show 0 < t from h) (by positivity)
  have he : Tendsto (fun t : ℝ => exp (-t/2 * V x)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun t : ℝ => exp (-t/2 * V x)) by fun_prop).continuousWithinAt
      (x:=0) (s:=Set.Ioi 0) |>.tendsto
  simp only [funding,mul_div_assoc]
  simpa only [Function.comp_def,one_mul] using he.mul ((theta_ratio_limit (averageH x)).comp ht)

lemma scaled_revenue [NeZero n] (p : Site n) {F : Heights n → ℝ} (hf : Measurable F)
    (hi : Integrable F (freeLaw p d a)) :
    Tendsto (fun t : ℝ => (∫x,funding t x * F x ∂freeLaw p d a) / theta (t*n^2) 0)
      (𝓝[>] 0) (𝓝 (∫ x,F x ∂freeLaw p d a)) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [←integral_div, mul_div_right_comm _ (F _) _]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hi.norm.const_mul 3) ?_
  · exact Eventually.of_forall fun t => ((funding_meas t).div_const _).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hu : 0 < t*(n:ℝ)^2 := by positivity
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (funding_nn _ _) (theta_nn _ _))]
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (zero_lt_one.trans_le (theta_zero hu))).mpr
        ((funding_le ht' x).trans ((theta_high hu _).trans (by linarith [theta_zero hu]))))
      (norm_nonneg _)
  filter_upwards with x
  simpa using (funding_tendsto x).mul_const (F x)

lemma law_limit [NeZero n] (p : Site n) (hd : 0 < d) (ha : 0 ≤ a)
    {F : Heights n → ℝ} (hf : Measurable F) (hp : invariant F) (hn : ∀ x,0 ≤ F x)
    (hi : Integrable F (freeLaw p d a))
    (hw : ∀ t : ℝ, 0<t → Integrable F (box n d a t .N).law) :
    Tendsto (fun t : ℝ => ∫ x,F x ∂(box n d a t .N).law) (𝓝[>] 0)
      (𝓝 (∫ x,F x ∂freeLaw p d a)) := by
  have := freeLaw_prob p hd a
  have hh := scaled_revenue p (F:=fun _ => 1) measurable_const
    (show Integrable (fun _ => (1:ℝ)) (freeLaw p d a) from integrable_const _)
  simp only [mul_one,integral_const,probReal_univ,smul_eq_mul] at hh
  have hv := (scaled_revenue p hf hi).div hh (by norm_num)
  simp only [div_one] at hv
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn' := Nat.pos_of_ne_zero (NeZero.ne n)
  have ht' : 0 < t := ht
  simp only [Pi.div_apply]
  rw [revenue p hd ha ht' hf hp hn (hw t ht'),revenue_one p hd ha ht']
  have hZ := (baseZ_pos p hd a ht').ne'
  have hθ := (zero_lt_one.trans_le (theta_zero (show 0 < t*(n:ℝ)^2 by positivity))).ne'
  field_simp

end Debye.Mass
