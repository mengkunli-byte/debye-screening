import DBSampleFinite

/-! Twelfth-moment averaging of a random sample of auxiliary pins. -/
noncomputable section
open Finset MeasureTheory
namespace Debye.Sampling
variable {κ Ω : Type} [Fintype κ] [Nonempty κ] {n : ℕ}

lemma pointwise (hn : 0 < n) (X : κ → Ω → ℝ) (x:Ω) :
    (∑ w : Fin n→κ,(delta X w x)^12) ≤
      ((Fintype.card (Fin n→κ):ℝ)*twelveCost) / ((n:ℝ)^6 * Fintype.card κ) *∑ i,(X i x)^12 := by
  let c := (∑ i,X i x)/(Fintype.card κ:ℝ)
  let a i := X i x - c
  have hz : ∑ i,a i = 0 := by
    simp only [a,c,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (by positivity),sub_self]
  have hd (w:Fin n→κ) : delta X w x = (∑ j,a (w j))/(n:ℝ) := by
    simp only [delta,a,c,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div]
    rw [mul_div_cancel_left₀ _ (by positivity)]
  simp_rw [hd,div_pow]
  rw [←sum_div]
  have hc : (∑ i,(a i)^12) ≤ 2^13*∑ i,(X i x)^12 := center_power (fun i => X i x)
  refine le_trans (div_le_div_of_nonneg_right ((sample_power (n:=n) a hz).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)))
      (by positivity)) ?_
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    pow_sub₀ _ (by positivity) (show 1 ≤ n from hn)]
  unfold twelveCost
  apply le_of_eq
  field_simp

variable [MeasurableSpace Ω] {μ : Measure Ω}

lemma delta_int (X : κ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hi : ∀ i, Integrable (fun x => (X i x)^12) μ) (w:Fin n→κ) :
    Integrable (fun x => (delta X w x)^12) μ := by
  have ha : Integrable (fun x => ∑ i,(X i x)^12) μ :=
    integrable_finsetSum _ (fun i _ => hi i)
  by_cases hn : 0 < n
  · refine (ha.const_mul (((Fintype.card (Fin n→κ):ℝ)*twelveCost) /
      ((n:ℝ)^6 * Fintype.card κ))).mono' ?_ ?_
    · unfold delta
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (even12.pow_nonneg _)]
      exact le_trans (single_le_sum (f:=fun w => (delta X w x)^12)
        (fun _ _ => even12.pow_nonneg _) (mem_univ w)) (pointwise hn X x)
  · have he : n = 0 := by omega
    subst n
    refine (ha.div_const (Fintype.card κ:ℝ)).mono' ?_ ?_
    · unfold delta
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (even12.pow_nonneg _)]
      simpa [delta,even12.neg_pow] using avg_pow (fun i => X i x)

theorem twelve (n : ℕ) (hn : 0 < n) [IsProbabilityMeasure μ] (X : κ → Ω → ℝ)
    {C : ℝ} (hX : ∀ i, Measurable (X i))
    (hi : ∀ i, Integrable (fun x => (X i x)^12) μ)
    (hh : ∀ i, (∫ x, (X i x)^12 ∂μ) ≤ C) :
    (∑ w : Fin n → κ, ∫ x,(delta X w x)^12 ∂μ) /
      (Fintype.card (Fin n → κ):ℝ) ≤ twelveCost*C/(n:ℝ)^6 := by
  let a := ((Fintype.card (Fin n→κ):ℝ)*twelveCost) / ((n:ℝ)^6 * Fintype.card κ)
  have hp := twelveCost_pos
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : Integrable (fun x => ∑ i,(X i x)^12) μ :=
    integrable_finsetSum _ (fun i _ => hi i)
  have hc : (∫ x, ∑ i,(X i x)^12 ∂μ) ≤ (Fintype.card κ:ℝ) * C := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [←integral_finsetSum _ (fun w _ => delta_int X hX hi w)]
  refine le_trans (div_le_div_of_nonneg_right
    (integral_mono (integrable_finsetSum _ (fun w _ => delta_int X hX hi w))
      (hb.const_mul a) (pointwise hn X)) (by positivity)) ?_
  rw [integral_const_mul]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc ha)
    (by positivity)) ?_
  unfold a
  exact le_of_eq (by field_simp)

end Debye.Sampling
