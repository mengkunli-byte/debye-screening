import DBFreeStrip

/-! The Gaussian anchor used to parametrize the constant-mode quotient is
irrelevant, also for unbounded observables. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid
variable {n : ℕ} {d : ℝ} (p q : Site n)

def exchange : Module.End ℝ (Heights n) where
  toFun x i := x i - (x p + x q)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' a x := by
    ext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

lemma exchange_apply (x : Heights n) (i : Site n) :
    exchange p q x i = x i - (x p+x q) := rfl

lemma exchange_flip (x : Heights n) : exchange p q (exchange p q x) = x := by
  ext i
  simp only [exchange_apply]
  ring

lemma exchange_volume : MeasurePreserving (exchange p q) := by
  have he : exchange p q * exchange p q = 1 := LinearMap.ext fun x => exchange_flip p q x
  have hd := congrArg LinearMap.det he
  rw [map_mul,map_one] at hd
  have hd' := congrArg abs hd
  rw [abs_mul,abs_one] at hd'
  have ht : |LinearMap.det (exchange p q)| = 1 := by
    nlinarith [abs_nonneg (LinearMap.det (exchange p q))]
  refine ⟨(exchange p q).continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Heights n))
    (show LinearMap.det (exchange p q) ≠ 0 from by intro hx;rw [hx] at ht;norm_num at ht)]
  simp [abs_inv,ht]

lemma exchange_weight (x : Heights n) :
    (anchor q d).weight (exchange p q x) = (anchor p d).weight x := by
  have he : (box n d 0 0 .N).q (exchange p q x) = (box n d 0 0 .N).q x := by
    simp [RealBox.q,box,exchange_apply]
  rw [RealBox.weight,RealBox.weight,anchor_q,he,anchor_q,
    show exchange p q x q = -x p by rw [exchange_apply];ring]
  simp [anchor,box,RealBox.phaseSum]

lemma exchange_center (x : Heights n) : centered (exchange p q x) = centered x := by
  have hn : 0 < Fintype.card (Site n) := Fintype.card_pos_iff.mpr ⟨p⟩
  ext i
  simp only [centered,averageH,exchange_apply,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

lemma exchange_pay (F : Heights n → ℝ) (hf : Measurable F)
    (he : ∀ x,F (exchange p q x) = F x) :
    (∫ x,F x ∂(anchor p d).law) = ∫ x,F x ∂(anchor q d).law := by
  have hi (f : Heights n → ℝ) (h : Measurable f) : (∫ x,f x) = ∫ x,f (exchange p q x) := by
    have hw := exchange_volume p q
    simpa only [hw.map_eq] using integral_map (μ:=volume) hw.measurable.aemeasurable h.aestronglyMeasurable
  have hp : (anchor q d).Z = (anchor p d).Z := by
    unfold RealBox.Z
    rw [hi _ (anchor q d).weight_cont.measurable]
    simp_rw [exchange_weight]
  rw [RealBox.eval,RealBox.eval,hp,hi (fun x => (anchor q d).weight x * F x) ((anchor q d).weight_cont.measurable.mul hf)]
  simp only [exchange_weight,he]

theorem freeLaw_eq (hd : 0 < d) (A : ℝ) : freeLaw p d A = freeLaw q d A := by
  have hp := (anchor p d).prob (anchored p d hd)
  have hq := (anchor q d).prob (anchored q d hd)
  have h : quotientBare p d = quotientBare q d := by
    have := quotientBare_prob p hd
    have := quotientBare_prob q hd
    ext S hS
    apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
    rw [←Measure.real,←Measure.real,←integral_indicator_one hS,←integral_indicator_one hS]
    have read_cont : Continuous (readFree (n:=n)) := by unfold readFree centered averageH; fun_prop
    let F := S.indicator (1 : Heights n → ℝ)
    have hm : Measurable (F ∘ readFree) := (measurable_one.indicator hS).comp read_cont.measurable
    have hi (u : Site n) :
        Integrable (fun v => F (readFree v)) ((anchor u d).law.prod angleLaw) := by
      have := (anchor u d).prob (anchored u d hd)
      refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
      by_cases hv : readFree v ∈ S <;> simp [F,hv]
    change (∫ x,F x ∂quotientBare p d) = ∫ x,F x ∂quotientBare q d
    have hF : Measurable F := measurable_one.indicator hS
    rw [quotientBare,quotientBare,integral_map read_cont.aemeasurable hF.aestronglyMeasurable,
      integral_map read_cont.aemeasurable hF.aestronglyMeasurable,
      integral_prod _ (hi p),integral_prod _ (hi q)]
    apply exchange_pay p q _ hm.stronglyMeasurable.integral_prod_right'.measurable
    intro x
    change (∫ y,F (readFree (exchange p q x,y)) ∂angleLaw) = ∫ y,F (readFree (x,y)) ∂angleLaw
    congr 1
    ext y
    congr 1
    ext i
    exact congrArg (fun v : Heights n => v i + y) (exchange_center p q x)
  rw [freeLaw,freeLaw,h]

end Debye.Grid
