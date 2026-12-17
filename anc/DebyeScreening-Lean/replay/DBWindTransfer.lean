import DBWindPrice

open scoped Classical
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins.Winding
open RealBox

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] {I J S : Finset ι}
  {A B : RealBox ι} (W : Winding ι κ S)


variable {r : ℝ} {F G : (ι → ℝ) → ℝ}

def chartEq (F G : (ι → ℝ) → ℝ) : Prop :=
  ∀ v, G (put S v) = W.chart.indicator (fun z => F (put S z)) v

lemma chart_int (h : A.Grounded) (ha : ∀ i,0 ≤ A.activity i)
    (hg : TestOn G S) (he : W.chartEq F G) :
    (∫ v in W.chart,fibre A Sᶜ (put S v) * F (put S v)) = ∫ x,A.weight x * G x := by
  have hh : (fun v => fibre A Sᶜ (put S v) * G (put S v)) =
      W.chart.indicator (fun v => fibre A Sᶜ (put S v) * F (put S v)) := by
    funext v
    rw [he v]
    by_cases hv : v ∈ W.chart <;> simp [Set.indicator,hv]
  rw [← (hg.probe_int h ha).2,hh,integral_indicator W.chart_meas]

theorem transfer (h : Restore A B) (hs : W.Spring A r) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hf : TestOn F S) (hg : TestOn G S) (he : W.chartEq F G)
    (hp : ∀ x k,F (x + W.offset k) = F x) :
    (∫ x,B.weight x * F x) ≤
      toll^Fintype.card κ * W.mass B Sᶜ 0 * ((∫ x,A.weight x * G x) / fibre A Sᶜ 0) := by
  rw [←W.probe h.top h.top_pos hf hp,←W.chart_int h.bot h.pos hg he,
    ←mul_div_assoc,mul_div_right_comm,← integral_const_mul]
  apply setIntegral_mono_on _ _ W.chart_meas
  · intro v hv
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (W.lift_price h hs hr hr' hv) (hf.lo _)
  · exact bounded_product (W.trace h.top h.top_pos disjoint_compl_left).1
      (hf.me.comp (put S).continuous_of_finiteDimensional.measurable)
      (fun u => by rw [abs_of_nonneg (hf.lo _)]; exact hf.hi _)
  · exact ((hf.probe_int h.bot h.pos).1.const_mul _).integrableOn

end Debye.Pins.Winding

