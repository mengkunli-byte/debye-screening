import DBSensorPacket

open Finset MeasureTheory
noncomputable section
namespace Debye.Sensor
open Grid RealBox

variable {J ι : Type} [Fintype J] [Fintype ι] {n : ℕ}
    (e : J × ι ↪ Site n) (u : Heights n) (p : Site n) {d : ℝ}
    (A : ℝ) (a : Cells J ι)

def tap (x : Heights n) : Cells J ι := fun j i => x (e (j,i))

def tapX (z : Heights n × Payload J ι) : Payload J ι :=
  (fieldSum u z.1 + z.2.1, tap e z.1 + z.2.2)

def source (a : Cells J ι) := Order.ext e (fun j => a j.1 j.2)

def bias (t : J → ℝ) (w : Cells J ι) :=
  Order.ext e (fun j => w j.1 j.2 + t j.1)

omit [Fintype J] [Fintype ι] in
lemma tapX_meas : Measurable (tapX e u) := by unfold tapX tap fieldSum; fun_prop

lemma tap_identity (t : J → ℝ) (w : Cells J ι) (x : Heights n) :
    feed a t (tap e x+w) = sensor (source e a) (bias e t w) x := by
  unfold feed signal sensor source bias
  rw [Order.ext_sum,Fintype.sum_prod_type]
  simp only [Order.ext_in,Pi.add_apply,tap,add_assoc]

lemma source_ge (ha : ∀ j i, 0 ≤ a j i) :
    0 ≤ source e a := by
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨⟨j,i⟩,rfl⟩ := hi
    rw [source,Order.ext_in]
    exact ha j i
  · rw [source,Order.ext_out _ _ _ hi]; exact le_rfl

lemma source_le (hA : 0 ≤ A) (ha : ∀ j i, a j i ≤ A) :
    ∀ i, source e a i ≤ A := by
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨⟨j,i⟩,rfl⟩ := hi
    rw [source,Order.ext_in]
    exact ha j i
  · rw [source,Order.ext_out _ _ _ hi]; exact hA

variable {L : ℝ → ℝ}
def actual (p : Site n) (d A : ℝ) (u : Heights n) (L : ℝ → ℝ) :=
  ∫ x, L (fieldSum u x) ∂freeLaw p d A

variable (hd : 0 < d) (hA : 0 ≤ A) (ha : ∀ j i, 0 ≤ a j i)
    (ha' : ∀ j i, a j i ≤ A) (hL : Admissible L) (hc : Continuous L)
    (hp : Function.Periodic L ((∑ i, u i) * (2*Real.pi))) (hl : ∀ t, 0 ≤ L t)

include hd hA ha ha' hL hc hp hl

lemma tapped_lower (w : Payload J ι) (t : J → ℝ) (b : ℝ) :
    (∫⁻ x, ENNReal.ofReal (feed a t ((tapX e u (x,w)).2)) *
            ENNReal.ofReal (actual p d A u L) ∂quotientBare p d) ≤
      ∫⁻ x, ENNReal.ofReal (feed a t ((tapX e u (x,w)).2)) *
            ENNReal.ofReal (L ((tapX e u (x,w)).1 - b)) ∂quotientBare p d := by
  have hn (x) : 0 ≤ sensor (source e a) (bias e t w.2) x := (Real.exp_pos _).le
  have hl' : 0 ≤ actual p d A u L := integral_nonneg fun _ => hl _
  have hh := free_loss p hd A (source e a) (bias e t w.2) u
    (source_ge e a ha) (source_le e A a hA ha') (b-w.1) hL hc hp
  have hi := realSensor_int p hd (source e a) (bias e t w.2)
  have hj := realSensor_loss p hd (source e a) (bias e t w.2) u (b-w.1) hL
  change (∫ _, _ ∂_) * actual p d A u L ≤ _ at hh
  rw [←integral_mul_const] at hh
  have hk := ENNReal.ofReal_le_ofReal hh
  rw [ofReal_integral_eq_lintegral_ofReal (hi.mul_const _) (ae_of_all _ fun x => mul_nonneg
      (hn x) hl'), ofReal_integral_eq_lintegral_ofReal hj
       (ae_of_all _ fun x => mul_nonneg (hn x) (hl _))] at hk
  simp only [ENNReal.ofReal_mul (hn _)] at hk
  simpa only [tapX,tap_identity,sub_sub_eq_add_sub] using hk

omit hd hA ha ha' hL hc hp hl in
def Dominates (q : Measure (Payload J ι)) (p : Site n) (d : ℝ) : Prop :=
   ∃ ξ : Measure (Payload J ι), IsProbabilityMeasure ξ ∧
    ((quotientBare p d).prod ξ).map (tapX e u) = q

variable {μ : J → Measure (ι → ℝ)} [∀ j, IsProbabilityMeasure (μ j)]
    {B : J → Order.CovOp ι} {D : ℝ}
    (g : ∀ j, Order.Centred (μ j) (B j))
    (h : ∀ j, Controlled (harmonic (μ j) (a j)) D)


omit hd hA ha ha' hL hc hp hl in
lemma transfer {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (ρ : Measure X) (ξ : Measure Y) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    {W : X × Y → Z} (hw : Measurable W)
    {f g : Z → ENNReal} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ y, (∫⁻ x, f (W (x,y)) ∂ρ) ≤ ∫⁻ x, g (W (x,y)) ∂ρ) (C : ENNReal) :
    (∫⁻ z, C * f z ∂(ρ.prod ξ).map W) ≤ ∫⁻ z, C * g z ∂(ρ.prod ξ).map W := by
  rw [lintegral_const_mul C hf,lintegral_const_mul C hg,lintegral_map hf hw,
      lintegral_map hg hw,lintegral_prod_symm (fun p => f (W p)) (hf.comp hw).aemeasurable,
      lintegral_prod_symm (fun p => g (W p)) (hg.comp hw).aemeasurable]
  exact mul_le_mul_right (lintegral_mono h) _

omit [∀ j, IsProbabilityMeasure (μ j)] in
lemma charge_lower {q : Measure (Payload J ι)}
    (hq : Dominates e u q p d) (F : (J → ℂ) → ℝ) :
    charge μ a D (fun _ _ => ENNReal.ofReal (actual p d A u L)) q ≤
    charge μ a D (fun t z => ENNReal.ofReal (L (t - F z))) q := by
  have := quotientBare_prob p hd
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
  exact transfer (quotientBare p d) ξ (tapX_meas e u) (hm.mul_const m) (hm.mul hh)
    (fun w => tapped_lower e u p A a hd hA ha ha' hL hc hp hl w b.1 Y)
      (ENNReal.ofReal (adjust μ a D b.2))

include h g in
/-- The observation bound used for neutral variance and the chord loss
on the zero mode. All microscopic randomizations have been integrated
out. `Dominates` is a separate, purely Gaussian matter. -/
theorem noisy_bound (P : Measure (J → ℝ)) [IsProbabilityMeasure P]
    (T : (J → ℝ) → ℝ) (hT : Measurable T) (F : (J → ℂ) → ℝ) (hF : Measurable F)
    (hq : Dominates e u (packet T μ P) p d) :
    ENNReal.ofReal (actual p d A u L) ≤
      ∫⁻ s, ∫⁻ x, ENNReal.ofReal (L (T s - F (wrap x))) ∂gaussPi D s ∂P := by
  let f := fun (t : ℝ) (z : J → ℂ) => ENNReal.ofReal (L (t - F z))
  have fm : Measurable (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  let m := ENNReal.ofReal (actual p d A u L)
  have cm : Measurable (Function.uncurry (fun (_ : ℝ) (_ : J → ℂ) => m)) := measurable_const
  have H := charge_lower e u p A a hd hA ha ha' hL hc hp hl (μ:=μ) (D:=D) hq F
  change charge μ a D (fun _ _ => m) (packet T μ P) ≤ charge μ a D f (packet T μ P) at H
  rw [packet_charge g h cm hT,packet_charge g h fm hT] at H
  simpa only [lintegral_const,measure_univ,mul_one] using H

end Debye.Sensor

