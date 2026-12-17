import DBLawUnique

/-! # Closed real-field identities
The linear identities are required almost surely for each tuple of tests;
the proof never intersects an uncountable family of full-measure sets.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye

def EvenScreen (μ : Law) : Prop :=
  ∀ f : Test, μ.map (RealField f) = μ.map (-RealField f)

variable {α : Type} {l : Filter α} {v : α → Law} {μ : Law}

theorem EvenScreen.center (h : EvenScreen μ) (f : Test) : (∫ a, a.1 f ∂μ) = 0 := by
  have e := congrArg (fun ν : Measure ℝ => ∫ x, x ∂ν) (h f)
  change (∫ x, x ∂μ.map (RealField f)) = ∫ x, x ∂μ.map (-RealField f) at e
  rw [integral_map (measurable_eval f).aemeasurable (show Measurable (fun x : ℝ => x) by fun_prop).aestronglyMeasurable,
      integral_map (measurable_eval f).neg.aemeasurable (show Measurable (fun x : ℝ => x) by fun_prop).aestronglyMeasurable] at e
  simp only [Pi.neg_apply, integral_neg] at e
  change (∫ x, RealField f x ∂μ) = 0
  linarith

lemma Grid.dirichlet_even {d : ℝ} (hd : 0 < d) (z bK : ℝ) (q : Square) (N : ℕ) :
    EvenScreen (dirichlet d z bK q N) := by
  intro f
  let B := box (order q N) d (act d z bK (mesh N)) 0 .D
  let F (x : Heights (order q N)) := screen q.center (mesh N) x f
  have hF (x) : F (-x) = -F x := by
    simp [F,screen,neg_mul,Finset.sum_neg_distrib,mul_neg]
  have hB (x) : B.weight (-x) = B.weight x := by
    unfold RealBox.weight RealBox.phaseSum
    rw [show B.q (-x) = B.q x by simpa using B.q_smul (-1) x]
    simp
  have := dirichlet_prob hd z bK q N
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have hm : Measurable (sample (n:=order q N) q.center (mesh N) d bK) := sample_measurable _ _ _ _
  simp only [dirichlet,Measure.map_map (measurable_eval f) hm,Measure.map_map (measurable_eval f).neg hm]
  rw [integral_map ((measurable_eval f).comp hm).aemeasurable g.continuous.aestronglyMeasurable,
      integral_map ((measurable_eval f).neg.comp hm).aemeasurable g.continuous.aestronglyMeasurable]
  change (∫ x, g (F x) ∂B.law) = ∫ x, g (-F x) ∂B.law
  rw [B.eval,B.eval,← integral_neg_eq_self (fun x => B.weight x * g (F x)) volume]
  simp_rw [hB,hF]

lemma Grid.dirichlet_linear (d z bK : ℝ) (q : Square) (N : ℕ) :
    RealLinear (dirichlet d z bK q N) := by
  intro f g h t he
  unfold dirichlet
  refine (ae_map_iff (sample_measurable _ _ _ _).aemeasurable ?_).mpr ?_
  · exact measurableSet_eq_fun (measurable_eval h)
      ((measurable_eval f).add (measurable_const.mul (measurable_eval g)))
  · exact ae_of_all _ fun x => by
      simp only [sample,screen,he,mul_add,Finset.sum_add_distrib]
      simp_rw [mul_left_comm (x _) t, ← Finset.mul_sum]
      ring

lemma RealLimit.even [l.NeBot] [IsProbabilityMeasure μ]
    (h : RealLimit l v μ) (he : ∀ᶠ i in l, EvenScreen (v i)) : EvenScreen μ := by
  intro f
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have p : Continuous (fun x : Unit → ℝ => g (x ())) :=
    g.continuous.comp (continuous_apply _)
  have n : Continuous (fun x : Unit → ℝ => g (-x ())) :=
    g.continuous.comp (continuous_apply _).neg
  have h₁ := h Unit (fun _ => f) _ p ⟨‖g‖, fun _ => g.norm_coe_le_norm _⟩
  have h₂ := h Unit (fun _ => f) _ n ⟨‖g‖, fun _ => g.norm_coe_le_norm _⟩
  rw [integral_map (measurable_eval f).aemeasurable g.continuous.aestronglyMeasurable,
      integral_map (measurable_eval f).neg.aemeasurable g.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique h₁ (Tendsto.congr' ?_ h₂)
  filter_upwards [he] with i hi
  have e := congrArg (fun ρ : Measure ℝ => ∫ x, g x ∂ρ) (hi f)
  rw [integral_map (measurable_eval f).aemeasurable g.continuous.aestronglyMeasurable,
      integral_map (measurable_eval f).neg.aemeasurable g.continuous.aestronglyMeasurable] at e
  exact e.symm

lemma RealLimit.linear [l.NeBot] [IsProbabilityMeasure μ]
    (h : RealLimit l v μ) (he : ∀ᶠ i in l, RealLinear (v i)) : RealLinear μ := by
  intro f g u t e
  let G := fun x : Fin 3 → ℝ => min 1 |x 2 - (x 0 + t*x 1)|
  let p : Fin 3 → Test := ![f,g,u]
  let F := fun a : Sample => min 1 |a.1 u - (a.1 f + t*a.1 g)|
  have hp (x) : 0 ≤ G x := le_min zero_le_one (abs_nonneg _)
  have hg : Continuous G := by unfold G; fun_prop
  have hb (x) : |G x| ≤ 1 := by rw [abs_of_nonneg (hp _)]; exact min_le_left _ _
  have ht : Tendsto (fun i => ∫ a, F a ∂v i) l (𝓝 (∫ a, F a ∂μ)) := h _ p G hg ⟨1,hb⟩
  have hi : Integrable F μ := (integrable_const (1:ℝ)).mono'
    (hg.measurable.comp (Measurable.of_eval (fun i => measurable_eval (p i)))).aestronglyMeasurable
      (ae_of_all _ fun a => hb (fun i => a.1 (p i)))
  have h0 : (∫ a, F a ∂μ) = 0 := by
    refine tendsto_nhds_unique ht (Tendsto.congr' ?_ tendsto_const_nhds)
    filter_upwards [he] with i ei
    symm
    rw [← integral_zero Sample ℝ (μ:=v i)]
    apply integral_congr_ae
    filter_upwards [ei f g u t e] with a ha
    simp [F,ha]
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ (fun a => show 0 ≤ F a from le_min zero_le_one (abs_nonneg _))) hi).mp h0
  filter_upwards [hz] with a ha
  by_contra hne
  exact (lt_min zero_lt_one (abs_pos.mpr (sub_ne_zero.mpr hne))).ne' ha

end Debye
