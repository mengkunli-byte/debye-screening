import DBPressureSeries
import DBPressure

/-! Jensen on the conditioning event only, before removing the cutoff.
The loss profile is Borel and independent of both activity and cutoff. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Press
variable {Ω Ψ Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ψ} {ρ : Measure Ξ} {q : Square} {d a p δ : ℝ}
    {κ : Measure (Ξ × Ξ)} {g : Plane → ℝ}
    {X : Ω → Probe → ℝ} {Y : Ψ → Probe → ℝ} {T : Ξ → Plane → ℝ}

def loss (q : Square) (a c : ℝ) (g : Plane → ℝ) (u : Plane → ℝ) :=
  ∫ x in q.core a, c * ((1-g x) * Real.cos (u x))

lemma cost_shift [IsProbabilityMeasure ρ] (hm : Measurable (Function.uncurry T))
    (h : Condition ρ T (volume.restrict q.inside) δ κ p g)
    {u : Plane → ℝ} (hu : Measurable u) (a c : ℝ) :
    p * Real.exp (loss q a c g u) ≤ ∫ r,Real.exp
      (wave q a c (fun r x => u x + difference T r x) r) ∂ρ.prod ρ := by
  have := h.prob
  have := q.core_finite a
  let J := fun r x => u x + difference T r x
  let f := fun r x => c * Real.cos (J r x)
  have hj : Measurable (Function.uncurry J) := (hu.comp measurable_snd).add (diff_meas hm)
  have hi : Integrable (Function.uncurry f) (κ.prod (volume.restrict (q.core a))) := by
    refine (integrable_const ‖c‖).mono' (measurable_const.mul hj.cos).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry,f,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hl : loss q a c g u = ∫ r,wave q a c J r ∂κ := by
    unfold wave
    rw [show (fun r => ∫ x in q.core a,c * Real.cos (J r x)) =
          fun r => ∫ x in q.core a,f r x by rfl,integral_integral_swap hi]
    simp only [f,J,integral_const_mul,h.cos,loss]
  refine le_trans (mul_le_mul_of_nonneg_left
    (Pressure.exp_integral_lower κ (f:=wave q a c J) hi.integral_prod_left
      (wave_exp κ q a c hj) hl.le) h.pos.le) ?_
  exact h.le _ (wave_exp _ _ _ _ hj) (fun _ => (Real.exp_pos _).le)

theorem cutoff_comparison [IsProbabilityMeasure ρ] (hx : GaussianBox .D q d μ X)
    (hy : GaussianBox .N q d ν Y) (hm : Measurable (Function.uncurry T))
    (hc : Coupled q μ X ν Y ρ T) (h : Condition ρ T (volume.restrict q.inside) δ κ p g)
    (ha : 0 < a) (c : ℝ) :
    p * (∫ ω, Real.exp (loss q a c g (fun x => X ω (.circle x a))) ∂μ) ≤
       ∫ ω,Real.exp (wave q a c (fun ω x => Y ω (.circle x a)) ω) ∂ν := by
  have := hx.1
  have := q.core_finite a
  let J := fun (r : (Ξ × Ξ) × Ω) x => X r.2 (.circle x a) + difference T r.1 x
  have hmJ : Measurable (Function.uncurry J) :=
    ((hx.2.2.1 a ha).comp (measurable_fst.snd.prodMk measurable_snd)).add
      ((diff_meas hm).comp (measurable_fst.fst.prodMk measurable_snd))
  have hi := wave_exp ((ρ.prod ρ).prod μ) q a c hmJ
  rw [wave_eq hx hy hm hc ha c,integral_prod_symm _ hi,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ (fun _ => mul_nonneg h.pos.le
    (Real.exp_pos _).le)) hi.integral_prod_right ?_
  exact ae_of_all _ fun ω => cost_shift hm h
    ((hx.2.2.1 a ha).comp (measurable_const.prodMk measurable_id)) a c

end Debye.Press
