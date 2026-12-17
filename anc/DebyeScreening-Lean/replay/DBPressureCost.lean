import DBPressureBall
/-! Conditioning a common pair of random shifts to a symmetric event.
Its averaged cosine is a fixed deterministic weight at all cutoffs. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Debye.Press
variable {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {T : Ξ → Plane → ℝ} {m : Measure Plane} [IsFiniteMeasure m]
    {δ : ℝ}

lemma diff_meas (hm : Measurable (Function.uncurry T)) :
    Measurable (Function.uncurry (difference T)) :=
  (hm.comp (measurable_fst.fst.prodMk measurable_snd)).sub
    (hm.comp (measurable_fst.snd.prodMk measurable_snd))

structure Condition (ρ : Measure Ξ) (T : Ξ → Plane → ℝ) (m : Measure Plane) (δ : ℝ)
    (κ : Measure (Ξ × Ξ)) (p : ℝ) (g : Plane → ℝ) : Prop where
  prob : IsProbabilityMeasure κ
  pos : 0 < p
  le : ∀ f : Ξ × Ξ → ℝ, Integrable f (ρ.prod ρ) → (∀ r,0 ≤ f r) →
    p * (∫ r, f r ∂κ) ≤ ∫ r, f r ∂ρ.prod ρ
  meas : Measurable g
  bdd : ∀ x, 0 ≤ g x ∧ g x ≤ 2
  cost : (∫ x,g x ∂m) ≤ δ
  cos : ∀ x u, (∫ r,Real.cos (u+difference T r x) ∂κ) = (1-g x) * Real.cos u

lemma condition (m : Measure Plane) [IsFiniteMeasure m]
    (ρ : Measure Ξ) [IsProbabilityMeasure ρ] (hm : Measurable (Function.uncurry T))
    (hd : 0 < δ) :
    ∃ κ p g, Condition ρ T m δ κ p g := by
  obtain ⟨A,ha,hp,hsmall⟩ := small m ρ hm hd
  let S := A ×ˢ A
  let M := ρ.prod ρ
  let κ := (M S)⁻¹ • M.restrict S
  have hs : MeasurableSet S := ha.prod ha
  have h0 : M S ≠ 0 := by
    rw [show M S = ρ A * ρ A by exact Measure.prod_prod _ _]
    exact mul_ne_zero hp.ne' hp.ne'
  have hp' := ENNReal.toReal_pos h0 (measure_ne_top M S)
  have hpκ : IsProbabilityMeasure κ := by
    constructor
    rw [show κ univ = (M S)⁻¹ * M.restrict S univ by rfl,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top M S)
  let G := fun (r : Ξ × Ξ) x => 1 - Real.cos (difference T r x)
  have hg : Measurable (Function.uncurry G) := measurable_const.sub (diff_meas hm).cos
  have hb (r : Ξ × Ξ) (x : Plane) : ‖G r x‖ ≤ 2 := by
    unfold G
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (difference T r x)]
  have hi : Integrable (Function.uncurry G) (κ.prod m) :=
    (integrable_const (2:ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ fun r => hb r.1 r.2)
  let g := fun x => ∫ r,G r x ∂κ
  have hmg : Measurable g := hg.stronglyMeasurable.integral_prod_left'.measurable
  refine ⟨κ,(M S).toReal,g,hpκ,hp',?_,hmg,?_,?_,?_⟩
  · intro f hf hl
    have hle : (∫ r in S, f r ∂M) ≤ (∫ r,f r ∂M) :=
      setIntegral_le_integral hf (ae_of_all _ hl)
    rw [show (∫ r,f r ∂κ) = ((M S)⁻¹).toReal • (∫ r in S, f r ∂M) by
      exact integral_smul_measure f _,ENNReal.toReal_inv,smul_eq_mul,mul_inv_cancel_left₀ hp'.ne']
    exact hle
  · intro x
    constructor
    · exact integral_nonneg (fun _ => sub_nonneg.mpr (Real.cos_le_one _))
    exact (le_abs_self _).trans <| (Real.norm_eq_abs _).ge.trans <| by
      simpa using norm_integral_le_of_norm_le (μ:=κ) (f:=fun r => G r x) (integrable_const (2:ℝ)) (ae_of_all _ fun r => hb r x)
  · unfold g
    rw [←integral_integral_swap hi]
    refine le_trans (b:=∫ _r, δ ∂κ) ?_ (by simp)
    refine integral_mono_ae hi.integral_prod_left (integrable_const _) ?_
    have hs' : ∀ᵐ r ∂κ, r ∈ S := Measure.ae_smul_measure (ae_restrict_mem (μ:=M) hs) _
    filter_upwards [hs'] with r hr using hsmall r hr
  · intro x u
    have hmx : Measurable (fun r => difference T r x) :=
      (diff_meas hm).comp (measurable_id.prodMk measurable_const)
    have hc : Integrable (fun r => Real.cos (difference T r x)) κ :=
      (integrable_const (1:ℝ)).mono' hmx.cos.aestronglyMeasurable
        (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hi' : Integrable (fun r => Real.sin (difference T r x)) κ :=
      (integrable_const (1:ℝ)).mono' hmx.sin.aestronglyMeasurable
        (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    have hs' : (∫ r, Real.sin (difference T r x) ∂κ) = 0 := by
      have hs'' := setIntegral_prod_swap (μ:=ρ) (ν:=ρ) A A
        (fun r => Real.sin (difference T r x))
      have he (r : Ξ × Ξ) : difference T r.swap x = -difference T r x := neg_sub _ _ |>.symm
      simp only [he,Real.sin_neg, integral_neg] at hs''
      unfold κ
      rw [integral_smul_measure,show (∫ r in S, Real.sin (difference T r x) ∂M) = 0 by
        exact eq_zero_of_neg_eq hs'',smul_zero]
    unfold g G
    simp_rw [Real.cos_add]
    rw [integral_sub (hc.const_mul _) (hi'.const_mul _),integral_const_mul,
      integral_const_mul,hs', integral_sub (integrable_const _) hc]
    simp only [integral_const,probReal_univ,smul_eq_mul]
    ring

end Debye.Press
