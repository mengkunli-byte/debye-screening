import DBPressureWhite
/-! Small balls in the separable space of integrated phases. No estimate
of their probabilities as a function of the tolerance is needed. -/
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section

namespace Debye.Press
open Grid
variable {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {T : Ξ → Plane → ℝ} {m : Measure Plane} [IsFiniteMeasure m]
    {δ : ℝ}

lemma phase_cost (a b : ℝ) :
    1 - Real.cos (a-b) ≤ dist (phase a) (phase b) := by
  have he : (phase (a-b)).re = Real.cos (a-b) := by simp [phase, Complex.exp_re]
  rw [← he,← Complex.one_re,← Complex.sub_re]
  refine (Complex.re_le_norm _).trans ?_
  rw [dist_comm,dist_eq_norm,← mul_one ‖1 - phase (a-b)‖,← phase_norm b,← norm_mul,
    sub_mul,one_mul,← phase_add,sub_add_cancel]

lemma mean_cost (hm : Measurable (Function.uncurry T)) (r : Ξ × Ξ) :
    Integrable (fun x => 1 - Real.cos (difference T r x)) m := by
  have h : Measurable (fun x => difference T r x) := by
    unfold difference
    exact (hm.comp (measurable_const.prodMk measurable_id)).sub
      (hm.comp (measurable_const.prodMk measurable_id))
  refine (integrable_const (2:ℝ)).mono' (measurable_const.sub h.cos).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (difference T r x)]

lemma small (m : Measure Plane) [IsFiniteMeasure m]
    (ρ : Measure Ξ) [IsProbabilityMeasure ρ] (hm : Measurable (Function.uncurry T))
    (hd : 0 < δ) :
    ∃ A : Set Ξ, MeasurableSet A ∧ 0 < ρ A ∧ ∀ r ∈ A ×ˢ A,
      (∫ x, 1-Real.cos (difference T r x) ∂m) ≤ δ := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let D := fun z x => phase (T z x)
  have hd' : Measurable (Function.uncurry D) := by
    exact (show Continuous phase by unfold phase; fun_prop).measurable.comp hm
  have hi (z : Ξ) : Integrable (D z) m :=
    (integrable_const (1:ℝ)).mono'
      (hd'.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun x => (phase_norm _).le)
  let G := fun z => (hi z).toL1 (D z)
  have hg (z : Ξ) : G z =ᵐ[m] D z := (hi z).coeFn_toL1
  obtain ⟨φ,hφ⟩ := TopologicalSpace.exists_dense_seq (Lp ℂ 1 m)
  let A := fun i => {z | dist (G z) (φ i) < δ/2}
  have hm' (i : ℕ) : MeasurableSet (A i) := by
    have e (z : Ξ) : dist (G z) (φ i) = ∫ x,dist (D z x) (φ i x) ∂m := by
      rw [L1.dist_eq_integral_dist]
      exact integral_congr_ae ((hg z).mono fun x hx => congrArg (dist · (φ i x)) hx)
    unfold A
    simp_rw [e]
    exact measurableSet_lt (hd'.dist ((Lp.stronglyMeasurable (φ i)).measurable.comp
      measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable measurable_const
  have hp : ∃ i, 0 < ρ (A i) := by
    by_contra! hn
    have h0 := measure_iUnion_null (fun i => nonpos_iff_eq_zero.mp (hn i))
    have e : (⋃ i,A i) = univ := Set.eq_univ_of_forall fun z =>
      mem_iUnion.mpr (hφ.exists_dist_lt (G z) (half_pos hd))
    simp [e] at h0
  obtain ⟨i,hp⟩ := hp
  refine ⟨A i,hm' i,hp,?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  have hc : dist (G u) (G v) < δ := by
    change dist (G u) (φ i) < δ / 2 at hu
    change dist (G v) (φ i) < δ / 2 at hv
    linarith [dist_triangle_right (G u) (G v) (φ i)]
  rw [L1.dist_eq_integral_dist] at hc
  refine le_trans ?_ hc.le
  refine integral_mono_ae (mean_cost hm _) ?_ ?_
  · simp_rw [dist_eq_norm]
    exact (((Lp.memLp (G u)).integrable le_rfl).sub
      ((Lp.memLp (G v)).integrable le_rfl)).norm
  filter_upwards [hg u,hg v] with x hx hy
  rw [hx,hy]
  exact phase_cost _ _

end Debye.Press
