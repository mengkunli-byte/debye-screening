import DBBLWeak
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ProbabilityTheory
namespace Debye.GBL
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsGaussian μ]

structure Nice (f : ℝ → E → ℝ) (g : ℝ → E → StrongDual ℝ E)
    (d : ℝ → E → ℝ) : Prop where
  bounded : ∃ B : ℝ, ∀ t, C1 (f t) (g t) B ∧ ∀ x, ‖d t x‖ ≤ B * (1+‖x‖)
  diff : ∀ t x, HasDerivAt (fun s => f s x) (d t x) t
  meas : ∀ t, Measurable (d t)

variable {a : E → ℝ} {b : E → StrongDual ℝ E} {M : ℝ}

omit [CompleteSpace E] [SecondCountableTopology E] in
lemma int_smooth (μ : Measure E) [IsGaussian μ] (ha : C1 a b M) (t:ℝ) (x:E) :
    Integrable (fun y => a (mix x y t)) μ := by
  have ca := ha.cont
  refine (integrable_const M).mono' ?_ (Eventually.of_forall (fun _ => ha.bd _))
  exact (show Continuous (fun y => a (mix x y t)) by unfold mix;fun_prop).aestronglyMeasurable

omit [CompleteSpace E] in
lemma c1_smooth (μ : Measure E) [IsGaussian μ] (ha : C1 a b M) (t:ℝ) :
    C1 (smooth μ a t) (fun x => Real.cos t • slope μ b t x) M := by
  have ca := ha.cont
  have cb := ha.contD
  have mp := ha.pos
  have cf (x : E) : HasFDerivAt (smooth μ a t) (Real.cos t • slope μ b t x) x := by
    let D := fun x y => Real.cos t • b (mix x y t)
    have hd (x y:E) : HasFDerivAt (fun x => a (mix x y t)) (D x y) x := by
      have h := (affine ha (Real.sin t • y) (Real.cos t) (Real.abs_cos_le_one _)).der x
      simpa only [D,mix,add_comm (Real.sin t • _)] using h
    unfold slope
    rw [←integral_smul]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=fun x y => a (mix x y t)) (F':=D) (s:=Set.univ) (bound:=fun _ => M) univ_mem
      (Eventually.of_forall fun x => (int_smooth μ ha t x).aestronglyMeasurable)
      (int_smooth μ ha t x)
      ((show Continuous (D x) by unfold D mix; fun_prop).aestronglyMeasurable) ?_
      (integrable_const _) (Eventually.of_forall fun y x _ => hd x y)
    filter_upwards with y x _
    unfold D
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t)).trans (ha.bdD _)
  have cs : Continuous (slope μ b t) :=
    continuous_of_dominated (fun x => (int_slope μ ha t x).aestronglyMeasurable)
      (fun _ => Eventually.of_forall fun _ => ha.bdD _) (integrable_const M)
      (Eventually.of_forall fun y => by unfold mix; fun_prop)
  refine ⟨continuous_iff_continuousAt.mpr (fun x => (cf x).continuousAt),
    by fun_prop,cf,?_,?_,mp⟩
  · intro x
    simpa [smooth] using norm_integral_le_of_norm_le (μ:=μ)
      (f:=fun y => a (mix x y t)) (integrable_const M) (Eventually.of_forall fun y => ha.bd _)
  · intro x
    rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one t)).trans
    simpa [slope] using norm_integral_le_of_norm_le (μ:=μ)
      (f:=fun y => b (mix x y t)) (integrable_const M) (Eventually.of_forall fun y => ha.bdD _)

omit [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
lemma C1.mono (ha : C1 a b M) {N : ℝ} (h : M ≤ N) : C1 a b N :=
  ⟨ha.cont,ha.contD,ha.der,fun x => (ha.bd x).trans h,fun x => (ha.bdD x).trans h,ha.pos.trans_le h⟩

lemma nice_smooth (μ : Measure E) [IsGaussian μ] (ha : C1 a b M) :
    Nice (smooth μ a) (fun t x => Real.cos t • slope μ b t x) (dt μ b) := by
  have cb := ha.contD
  have mp := ha.pos
  have hp : 0 ≤ ∫ x, ‖x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hi (x:E) : Integrable (fun y => M*(‖x‖+‖y‖)) μ :=
    ((integrable_const _).add (IsGaussian.integrable_id.norm)).const_mul _
  have hb (x y:E) (t:ℝ) :
      ‖b (mix x y t) (vel x y t)‖ ≤ M*(‖x‖+‖y‖) :=
    ((b _).le_opNorm _).trans (mul_le_mul (ha.bdD _) (vel_bound _ _ _) (norm_nonneg _) mp.le)
  refine ⟨⟨M*(1+∫ x, ‖x‖ ∂μ),?_⟩,?_,?_⟩
  · intro t
    refine ⟨(c1_smooth μ ha t).mono (by nlinarith),fun x => ?_⟩
    unfold dt
    refine (norm_integral_le_of_norm_le (hi x) (Eventually.of_forall fun y => hb x y t)).trans ?_
    rw [integral_const_mul, integral_add (integrable_const _) (show Integrable (fun x => ‖x‖) μ from IsGaussian.integrable_id.norm)]
    simp only [integral_const,probReal_univ,one_smul]
    nlinarith [mul_nonneg mp.le (mul_nonneg hp (norm_nonneg x))]
  · intro t x
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s:=Set.univ) (F:=fun t y => a (mix x y t)) (F':=fun t y => b (mix x y t) (vel x y t))
      (x₀:=t) univ_mem (Eventually.of_forall fun t => (int_smooth μ ha t x).aestronglyMeasurable)
      (int_smooth μ ha t x) ?_ (Eventually.of_forall fun y t _ => hb x y t) (hi x)
      (Eventually.of_forall fun y t _ => (ha.der _).comp_hasDerivAt t (mix_d x y t))).2
    apply Continuous.aestronglyMeasurable
    unfold vel mix; fun_prop
  · intro t
    exact (show Continuous (fun p : E × E => b (mix p.1 p.2 t) (vel p.1 p.2 t))
      by unfold mix vel; fun_prop).stronglyMeasurable.integral_prod_right'.measurable

variable {f : ℝ → E → ℝ} {g : ℝ → E → StrongDual ℝ E} {d : ℝ → E → ℝ}

lemma Nice.integral_d (h : Nice f g d) (μ : Measure E) [IsGaussian μ] (t:ℝ) :
    HasDerivAt (fun s => ∫ x, f s x ∂μ) (∫ x, d t x ∂μ) t := by
  obtain ⟨B,hb⟩ := h.bounded
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=Set.univ) (F:=f) (F':=d) (x₀:=t)
    univ_mem (Eventually.of_forall fun s => (hb s).1.cont.aestronglyMeasurable)
    ((integrable_const B).mono' (hb t).1.cont.aestronglyMeasurable
      (Eventually.of_forall (hb t).1.bd))
    (h.meas t).aestronglyMeasurable (Eventually.of_forall fun x r _ => (hb r).2 x)
    (((integrable_const 1).add IsGaussian.integrable_id.norm).const_mul B)
    (Eventually.of_forall fun x s _ => h.diff s x)).2

lemma Nice.integrable_d (h : Nice f g d) (μ : Measure E) [IsGaussian μ] (t:ℝ) :
    Integrable (d t) μ := by
  obtain ⟨B,hb⟩ := h.bounded
  exact (((integrable_const 1).add IsGaussian.integrable_id.norm).const_mul B).mono'
    (h.meas t).aestronglyMeasurable (Eventually.of_forall (hb t).2)

end Debye.GBL

