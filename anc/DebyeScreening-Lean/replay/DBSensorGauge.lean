import DBSensorProduct

/-! A change of section for the free real field modulo a common 2π.
Only periodic integrands are identified under this change. -/
open Finset MeasureTheory
noncomputable section
namespace Debye.Sensor
open Grid RealBox

variable {J ι : Type} [Fintype J] [Fintype ι] {n : ℕ}
    (e : J × ι ↪ Site n) (u : Heights n) (p : Site n) {d : ℝ}
    (A : ℝ) (a : Cells J ι) (C : Observable (Site n))

def reroot (y : Heights n × ℝ) : Heights n := fun i => y.1 i - C y.1 + y.2

def carrier (p : Site n) (d : ℝ) (C : Observable (Site n)) :=
  ((anchor p d).law.prod angleLaw).map (reroot C)

lemma reroot_ct : Continuous (reroot C) := by
  have := C.continuous_of_finiteDimensional
  unfold reroot; fun_prop

lemma carrier_ip (p : Site n) (hd : 0 < d) :
    IsProbabilityMeasure (carrier p d C) := by
  have := (anchor p d).prob (anchored p d hd)
  exact (Measure.isProbabilityMeasure_map_iff (reroot_ct C).aemeasurable).2 inferInstance

lemma angular_shift (x : Heights n) (f : Heights n → ℝ) (hf : Continuous f)
    (hp : periodic f) (hn : ∀ x, 0 ≤ f x) :
    (∫⁻ t, ENNReal.ofReal (f (reroot C (x,t))) ∂angleLaw) =
      ∫⁻ t, ENNReal.ofReal (f (readFree (x,t))) ∂angleLaw := by
  have hh (g : ℝ → ℝ) (hg : Continuous g) : Integrable g angleLaw := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s:=Set.Icc 0 (2*Real.pi)) hg.continuousOn
    exact (integrable_const M).mono' hg.aestronglyMeasurable
      (angle_support.mono fun t ht => hM t ht)
  have ha := hh (fun t => f (reroot C (x,t))) (hf.comp ((reroot_ct C).comp (show Continuous (fun t : ℝ => (x,t)) by fun_prop)))
  have hb := hh (fun t => f (readFree (x,t))) (hf.comp (Grid.read_cont.comp (show Continuous (fun t : ℝ => (x,t)) by fun_prop)))
  rw [←ofReal_integral_eq_lintegral_ofReal ha (ae_of_all _ fun _ => hn _),
    ←ofReal_integral_eq_lintegral_ofReal hb (ae_of_all _ fun _ => hn _)]
  apply congrArg ENNReal.ofReal
  refine Eq.trans ?_ (rotate_integral (hp x) (averageH x - C x))
  exact integral_congr_ae (ae_of_all _ (fun t => congrArg f (by
    ext; simp [reroot,readFree,Grid.centered]; ring)))

lemma gauge_change (p : Site n) (hd : 0 < d) (f : Heights n → ℝ)
    (hf : Continuous f) (hp : periodic f) (hn : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂carrier p d C) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂quotientBare p d := by
  have := (anchor p d).prob (anchored p d hd)
  rw [carrier,quotientBare,lintegral_map hf.measurable.ennreal_ofReal (reroot_ct C).measurable,
    lintegral_map hf.measurable.ennreal_ofReal Grid.read_cont.measurable,
    lintegral_prod (fun z => ENNReal.ofReal (f (reroot C z))) (hf.comp (reroot_ct C)).measurable.ennreal_ofReal.aemeasurable,
    lintegral_prod (fun z => ENNReal.ofReal (f (readFree z))) (hf.comp Grid.read_cont).measurable.ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun x => angular_shift C x f hf hp hn

def Gauged (q : Measure (Payload J ι)) (p : Site n) (d : ℝ) : Prop :=
   ∃ ξ : Measure (Payload J ι), IsProbabilityMeasure ξ ∧
    ((carrier p d C).prod ξ).map (tapX e u) = q

variable {L : ℝ → ℝ}
variable (hd : 0 < d) (hA : 0 ≤ A) (ha : ∀ j i, 0 ≤ a j i)
    (ha' : ∀ j i, a j i ≤ A) (hL : Admissible L) (hc : Continuous L)
    (hp : Function.Periodic L ((∑ i, u i) * (2*Real.pi))) (hl : ∀ t, 0 ≤ L t)

include hd hA ha ha' hL hc hp hl

lemma gauged_lower (w : Payload J ι) (t : J → ℝ) (b : ℝ) :
    (∫⁻ x, ENNReal.ofReal (feed a t ((tapX e u (x,w)).2)) *
            ENNReal.ofReal (actual p d A u L) ∂carrier p d C) ≤
      ∫⁻ x, ENNReal.ofReal (feed a t ((tapX e u (x,w)).2)) *
            ENNReal.ofReal (L ((tapX e u (x,w)).1 - b)) ∂carrier p d C := by
  have hn (x) : 0 ≤ sensor (source e a) (bias e t w.2) x := (Real.exp_pos _).le
  have hl' : 0 ≤ actual p d A u L := integral_nonneg fun _ => hl _

  have cc : Continuous (sensor (source e a) (bias e t w.2)) := by unfold sensor; fun_prop
  have h₁ := gauge_change C p hd (fun x => sensor (source e a) (bias e t w.2) x *
      actual p d A u L) (cc.mul continuous_const)
      (fun x m => congrArg (fun r => r * actual p d A u L)
        (realSensor_periodic (source e a) (bias e t w.2) x m))
      (fun x => mul_nonneg (hn x) hl')
  have h₂ := gauge_change C p hd (fun x => sensor (source e a) (bias e t w.2) x * L (fieldSum u x - (b-w.1))) (cc.mul (hc.comp (show Continuous
      (fun x => fieldSum u x - (b-w.1)) by unfold fieldSum; fun_prop)))
      (app_periodic (source e a) (bias e t w.2) u (b-w.1) hp)
      (fun x => mul_nonneg (hn x) (hl _))
  have old := tapped_lower e u p A a hd hA ha ha' hL hc hp hl w t b
  simp only [ENNReal.ofReal_mul (hn _),sub_sub_eq_add_sub] at h₁ h₂
  simp only [tapX,tap_identity,h₁,h₂] at old ⊢
  exact old
variable {μ : J → Measure (ι → ℝ)} [∀ j, IsProbabilityMeasure (μ j)]
    {B : J → Order.CovOp ι} {D : ℝ}
    (g : ∀ j, Order.Centred (μ j) (B j))
    (h : ∀ j, Controlled (harmonic (μ j) (a j)) D)
omit [∀ j, IsProbabilityMeasure (μ j)] in
lemma gauged_charge {q : Measure (Payload J ι)}
    (hq : Gauged e u C q p d) (F : (J → ℂ) → ℝ) :
    charge μ a D (fun _ _ => ENNReal.ofReal (actual p d A u L)) q ≤
    charge μ a D (fun t z => ENNReal.ofReal (L (t - F z))) q := by
  have := carrier_ip C p hd
  obtain ⟨ξ,hξ,rfl⟩ := hq
  unfold charge priced
  apply lintegral_mono
  intro b
  let Y := F (reply b)
  let m := ENNReal.ofReal (actual p d A u L)
  let G (z : Payload J ι) := ENNReal.ofReal (feed a b.1 z.2)
  have hm : Measurable G := by unfold G feed signal; fun_prop
  have hh : Measurable (fun z : Payload J ι => ENNReal.ofReal (L (z.1 - Y))) := by fun_prop
  simp only [mul_assoc]
  exact transfer (carrier p d C) ξ (tapX_meas e u) (hm.mul_const m) (hm.mul hh)
    (fun w => gauged_lower e u p A a C hd hA ha ha' hL hc hp hl w b.1 Y)
      (ENNReal.ofReal (adjust μ a D b.2))

include h g in
/-- The observation bound used for neutral variance and the chord loss
on the zero mode. All microscopic randomizations have been integrated
out. `Dominates` is a separate, purely Gaussian matter. -/
theorem gauged_bound (P : Measure (J → ℝ)) [IsProbabilityMeasure P]
    (T : (J → ℝ) → ℝ) (hT : Measurable T) (F : (J → ℂ) → ℝ) (hF : Measurable F)
    (hq : Gauged e u C (packet T μ P) p d) :
    ENNReal.ofReal (actual p d A u L) ≤
      ∫⁻ s, ∫⁻ x, ENNReal.ofReal (L (T s - F (wrap x))) ∂gaussPi D s ∂P := by
  let f := fun (t : ℝ) (z : J → ℂ) => ENNReal.ofReal (L (t - F z))
  have fm : Measurable (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  let m := ENNReal.ofReal (actual p d A u L)
  have cm : Measurable (Function.uncurry (fun (_ : ℝ) (_ : J → ℂ) => m)) := measurable_const
  have H := gauged_charge e u p A a C hd hA ha ha' hL hc hp hl (μ:=μ) (D:=D) hq F
  change charge μ a D (fun _ _ => m) (packet T μ P) ≤ charge μ a D f (packet T μ P) at H
  rw [packet_charge g h cm hT,packet_charge g h fm hT] at H
  simpa only [lintegral_const,measure_univ,mul_one] using H

end Debye.Sensor

