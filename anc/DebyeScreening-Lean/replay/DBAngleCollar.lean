import DBAngleMarks

/-! Boundary collars are harmless in the entire stable range d < 1.
Neither the marks nor their supports need to stay off the boundary. -/
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace Debye.Angular
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
    {Q R : Square} {b : Wall} {d ε : ℝ}

lemma Outer.of_subset (h : Q.inside ⊆ R.inside) : Outer Q R := by
  have hx : ‖Q.center - R.center‖ < R.radius := h (by simpa [Square.inside] using Q.pos)
  let r := R.radius - ‖Q.center - R.center‖
  have hr : 0 < r := sub_pos.mpr hx
  have hv : ∃ v : Plane, ‖v‖ = 1 ∧ ‖Q.center - R.center‖ • v = Q.center - R.center := by
    by_cases hz : Q.center - R.center = 0
    · exact ⟨(1,0), by simp [Prod.norm_def],by simp [hz]⟩
    have hp := norm_pos_iff.mpr hz
    refine ⟨‖Q.center - R.center‖⁻¹ • (Q.center - R.center),?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    · rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  obtain ⟨v,hv,he⟩ := hv
  by_contra! hh
  have hrq : r < Q.radius := sub_lt_iff_lt_add.mpr (lt_of_not_ge hh)
  have hc : Q.center + r • v ∈ Q.inside := by
    simpa [Square.inside,norm_smul,hv,abs_of_pos hr] using hrq
  have hm : ‖Q.center + r • v - R.center‖ < R.radius := h hc
  rw [add_sub_right_comm,←he,←add_smul,norm_smul,hv,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hm
  unfold r at hm
  linarith

lemma core_area (q : Square) {u : ℝ} (h : u < q.radius) :
    volume.real (q.core u) = (q.radius-u)^2 * volume.real (Metric.ball (0:Plane) 1) := by
  have he : q.core u = Metric.ball q.center (q.radius-u) := by
    ext y
    simp [Square.core,dist_eq_norm,lt_sub_iff_add_lt]
  rw [he,measureReal_def, Measure.addHaar_ball volume q.center (sub_nonneg.mpr h.le),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [Module.finrank_prod,measureReal_def]

def rim (Q : Square) (ε : ℝ) := Q.core (-ε) \ Q.core ε

def width (Q : Square) := 4*Q.radius*volume.real (Metric.ball (0:Plane) 1)

lemma width_nonneg (Q : Square) : 0 ≤ width Q := by
  have := Q.pos
  unfold width
  positivity

lemma core_lt_top (q : Square) (ε : ℝ) : volume (q.core ε) < ⊤ := by
  have := q.core_finite ε
  exact lt_top_iff_ne_top.mpr (isFiniteMeasure_restrict.mp this)

lemma rim_area (Q : Square) (he : 0 < ε) (hs : ε < Q.radius) :
    volume.real (rim Q ε) = width Q * ε := by
  have hi : Q.core ε ⊆ Q.core (-ε) := by
    intro y hy
    simp only [Square.core,mem_ofPred_eq] at hy ⊢
    linarith
  rw [rim,measureReal_sdiff hi (meas ..) (core_lt_top Q _).ne, core_area Q (by linarith),
    core_area Q hs,width]
  ring

lemma rim_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U S : Set Plane} {f : Plane → E} (hf : IntegrableOn f U)
    (hU : MeasurableSet U) (hs : MeasurableSet S) (hu : S ⊆ U)
    {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) (h : ∀ y ∈ U \ S,y ∉ rim Q ε → f y = 0)
    (he : 0 < ε) (hε : ε < Q.radius) :
    ‖(∫ y in U,f y) - (∫ y in S,f y)‖ ≤ C * (width Q * ε) := by
  rw [←setIntegral_sdiff hs hf hu]
  have hr : MeasurableSet (rim Q ε) := (meas ..).diff (meas ..)
  have hEq : (∫ y in U \ S,f y) = ∫ y in rim Q ε ∩ (U \ S), f y := by
    rw [←Measure.restrict_restrict hr]
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_restrict_mem (show MeasurableSet (U \ S) from hU.diff hs)] with y hy h'
    exact h y hy h'
  rw [hEq,←rim_area Q he hε]
  have hm : rim Q ε ∩ (U \ S) ⊆ rim Q ε := inter_subset_left
  have ht := measure_lt_top_mono (show rim Q ε ⊆ Q.core (-ε) from sdiff_subset) (core_lt_top Q _)
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top_mono hm ht)
    (fun y _ => hC y)).trans ?_
  exact mul_le_mul_of_nonneg_left (measureReal_mono hm ht.ne) ((norm_nonneg (f 0)).trans (hC _))


lemma reg_bound (hg : GaussianBox b R d μ X) (he : 0 < ε)
    (hε : ε < Q.radius) (ho : Outer Q R) {w : Weight}
    (hw : ∀ y, y ∉ Q.inside → w y = 0) {M : ℝ} (hM : ∀ y, ‖w y‖ ≤ M) (x : Ω) :
    ‖regularized Q d ε w (X x) - regularized R d ε w (X x)‖ ≤
      ε^(1-d) * (width Q * M) := by
  let f (y : Plane) := w y * phase (X x (.circle y ε))
  have hf (y) : ‖f y‖ = ‖w y‖ := by simp [f, Grid.phase_norm]
  have hr : IntegrableOn f (R.core ε) := by
    apply (w.bound_core R ε).norm.mono'
    · exact (w.meas.mul ((show Continuous phase by unfold phase;fun_prop).measurable.comp
        ((hg.2.2.1 ε he).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
    exact ae_of_all _ fun y => (hf y).le
  have hi : ∀ y ∈ R.core ε \ Q.core ε, y ∉ rim Q ε → f y = 0 := by
    intro y hy hn
    apply mul_eq_zero_of_left
    apply hw
    intro hq
    apply hn
    refine ⟨?_,hy.2⟩
    change ‖y-Q.center‖ < Q.radius at hq
    change ‖y-Q.center‖ + -ε < Q.radius
    linarith
  rw [norm_sub_rev,regularized,regularized,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos he _),Real.rpow_sub he,Real.rpow_one,
    Real.rpow_neg he.le]
  refine le_trans (mul_le_mul_of_nonneg_left (rim_bound hr (meas ..) (meas ..) (ho.core ε)
    (fun y => (hf y).trans_le (hM y)) hi he hε) (by positivity)) ?_
  exact le_of_eq (by ring)

lemma pot_bound (hg : GaussianBox b R d μ X) (he : 0 < ε)
    (hε : ε < Q.radius) {a : Plane → ℝ} (ha : Profile a)
    {M : ℝ} (hM : ∀ y, |a y| ≤ ε^(-d)*M) (x : Ω) :
    |potential (guarded Q R ε) ε a X x - potential (R.core ε) ε a X x| ≤
      ε^(1-d) * (width Q * M) := by
  let f (y : Plane) := a y * Real.cos (X x (.circle y ε))
  have hb (y) : ‖f y‖ ≤ ε^(-d)*M := by
    simp only [f,norm_mul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hM y)
  have hr : IntegrableOn f (R.core ε) := by
    have := R.core_finite ε
    exact (integrable_const _).mono' (ha.meas.mul
      ((hg.2.2.1 ε he).comp (measurable_const.prodMk measurable_id)).cos).aestronglyMeasurable
      (ae_of_all _ hb)
  rw [←Real.norm_eq_abs,norm_sub_rev]
  refine (rim_bound hr (meas ..) ((meas R ε).diff ((meas Q (-ε)).diff (meas Q ε)))
    sdiff_subset hb (fun y hy hn => (hy.2 ⟨hy.1,hn⟩).elim) he hε).trans ?_
  rw [Real.rpow_sub he,Real.rpow_one,Real.rpow_neg he.le]
  exact le_of_eq (by ring)

end Debye.Angular
