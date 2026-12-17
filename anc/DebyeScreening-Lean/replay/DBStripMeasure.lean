import DBStripSwap

/-! Integrating against the anchored Gaussian produces the massless free
density on a single fundamental strip, for bounded periodic measurable
readings. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Debye.Grid
variable {n : ℕ} (p : Site n) {d A : ℝ}

lemma anchor_gauge {G : Heights n → ℝ}
    (hp : ∀ x, G (fun i => x i + (2*Real.pi)) = G x)
    (x : Heights n) :
    (∫ t, G (readFree (x,t)) ∂angleLaw) =
      ∫ t, G (swapAnchor p (x,t)).1 ∂angleLaw := by
  have per : Function.Periodic (fun t => G (swapAnchor p (x,t)).1) (2*Real.pi) := by
    intro t
    simpa only [swapAnchor_apply,add_assoc] using hp (swapAnchor p (x,t)).1
  refine Eq.trans ?_ (rotate_integral per (x p-averageH x))
  apply integral_congr_ae
  exact Eventually.of_forall fun t => congrArg G (by
    ext; simp only [readFree,centered,swapAnchor_apply];ring)

lemma bare_gauge (hd : 0 < d) {G : Heights n → ℝ} {M : ℝ} (hm : Measurable G)
    (hp : ∀ x, G (fun i => x i + (2*Real.pi)) = G x)
    (hb : ∀ x, ‖G x‖ ≤ M) :
    (∫ x, G x ∂quotientBare p d) * (anchor p d).Z * (2*Real.pi) =
      ∫ z, (anchor p d).weight z.1 *
        (Set.Ioc 0 (2*Real.pi)).indicator (fun t => G (swapAnchor p (z.1,t)).1) z.2
        ∂(volume.prod volume) := by
  let B := anchor p d
  have ih := anchored p d hd
  have ip := B.prob ih
  let E := Set.Ioc (0:ℝ) (2*Real.pi)
  have hm' : Measurable (fun z => G (swapAnchor p z).1) :=
    hm.comp ((swapAnchor_volume p).measurable.fst)
  have it := (integrableOn_const (C:=M) (s:=E) (μ:=volume)
    (by unfold E;rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc
  have hi : Integrable (fun z : Heights n × ℝ => B.weight z.1 *
      E.indicator (fun t => G (swapAnchor p (z.1,t)).1) z.2) (volume.prod volume) := by
    have hu := (B.weight_int ih).mul_prod it
    have hmf : Measurable (fun z : Heights n × ℝ =>
        E.indicator (fun t => G (swapAnchor p (z.1,t)).1) z.2) :=
      hm'.indicator (measurable_snd (show MeasurableSet E from measurableSet_Ioc))
    apply hu.mono' ((B.weight_cont.measurable.comp measurable_fst).mul hmf).aestronglyMeasurable
    filter_upwards with z
    rw [Pi.mul_apply,Function.comp_apply,norm_mul,Real.norm_eq_abs,abs_of_pos (B.weight_pos _)]
    apply mul_le_mul_of_nonneg_left _ (B.weight_pos _).le
    by_cases h : z.2 ∈ E
    · simp only [Set.indicator_of_mem h]; exact hb _
    · simp only [Set.indicator_of_notMem h,norm_zero,le_refl]
  have hr : Continuous (readFree (n:=n)) := by unfold readFree centered averageH;fun_prop
  have hgi : Integrable (fun z => G (readFree z)) (B.law.prod angleLaw) :=
    (integrable_const M).mono' (hm.comp hr.measurable).aestronglyMeasurable (ae_of_all _ (fun _ => hb _))
  rw [quotientBare,integral_map hr.aemeasurable hm.aestronglyMeasurable,integral_prod _ hgi,
    integral_prod _ hi]
  simp_rw [anchor_gauge p hp,integral_const_mul]
  rw [B.eval,div_mul_cancel₀ _ (B.Z_pos ih).ne',←integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_indicator measurableSet_Ioc]
  rw [angleLaw,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal Real.two_pi_pos.le,
    smul_eq_mul]
  field_simp

lemma strip_shape (hd : 0 < d) {G : Heights n → ℝ} {M : ℝ} (hm : Measurable G)
    (hp : ∀ x, G (fun i => x i + (2*Real.pi)) = G x)
    (hb : ∀ x, ‖G x‖ ≤ M) :
    (∫ x, G x ∂quotientBare p d) * (anchor p d).Z * (2*Real.pi) =
      (∫ x in strip p, (box n d 0 0 .N).weight x * G x) * (∫ t, bell t) := by
  let B := box n d 0 0 .N
  let H := (strip p).indicator (fun x => B.weight x * G x)
  have hH : Measurable H := (B.weight_cont.measurable.mul hm).indicator (strip_meas p)
  have hbell : Measurable bell := by unfold bell;fun_prop
  have hr := swapAnchor_volume p
  have hz : Measurable (fun z : Heights n × ℝ => H z.1 * bell z.2) :=
    (hH.comp measurable_fst).mul (hbell.comp measurable_snd)
  rw [bare_gauge p hd hm hp hb,←integral_indicator (strip_meas p),
    ←integral_prod_mul H bell]
  refine Eq.trans ?_ (show (∫ z, H (swapAnchor p z).1 * bell (swapAnchor p z).2 ∂volume.prod volume) =
      ∫ z, H z.1 * bell z.2 ∂volume.prod volume from by
        exact (integral_map hr.measurable.aemeasurable hz.aestronglyMeasurable).symm.trans
          (congrArg (fun m => ∫ z : Heights n × ℝ, H z.1 * bell z.2 ∂m) hr.map_eq))
  apply integral_congr_ae
  filter_upwards with x
  have hx : (swapAnchor p x).1 p = x.2 := by simp [swapAnchor_apply]
  rw [anchor_split p d x]
  by_cases h : x.2 ∈ Set.Ioc 0 (2*Real.pi) <;>
    simp only [H,strip,Set.indicator,Set.mem_ofPred_eq,hx,h,ite_true,ite_false] <;>
    simp only [swapAnchor_apply,B] <;> ring

end Debye.Grid
