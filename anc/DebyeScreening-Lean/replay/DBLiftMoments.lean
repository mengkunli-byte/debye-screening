import DBLiftBudget

/-! Uniform moments and exponential stabilization for integer box lifts. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical ENNReal
namespace Debye.Lift
open Grid Cross
variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {d : Ω → Data m} {B : ℝ} {p : ℕ}

def WitnessMoment (μ : Measure Ω) (d : Ω → Data m) (B : ℝ) : Prop :=
  ∀ C : Finset Cell, ∫⁻ x, ENNReal.ofReal (Real.exp (B*load (d x) C)) ∂μ ≤
    ENNReal.ofReal (Real.exp ((B/16)*C.card))

theorem WitnessMoment.cost (h : WitnessMoment μ d B) (hd : Measurable d)
    (hB : 80000 ≤ B) (i : Site m) :
    Integrable (fun x => witnessCost B (d x) i) μ ∧
      (∫ x, witnessCost B (d x) i ∂μ) ≤ 2 := by
  let F (C : Finset Cell) (x : Ω) := Real.exp (B*load (d x) C)
  let G (C : Finset Cell) (x : Ω) := Real.exp (B*load (d x) C - B/8*C.card)
  have fn (C) : 0 ≤ᵐ[μ] F C := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have fi (C) : Integrable (F C) μ := by
    refine ⟨((measurable_of_countable fun y : Data m => Real.exp (B*load y C)).comp hd).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (fn C)).mpr ?_⟩
    exact lt_of_le_of_lt (h C) ENNReal.ofReal_lt_top
  have fb (C) : (∫ x,F C x ∂μ) ≤ Real.exp ((B/16)*C.card) := by
    rw [←ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,ofReal_integral_eq_lintegral_ofReal
      (fi C) (fn C)]
    exact h C
  have ge (C) : G C = fun x => F C x / Real.exp (B/8*C.card) :=
    funext fun _ => Real.exp_sub _ _
  have gi (C) : Integrable (G C) μ := by rw [ge]; exact (fi C).div_const _
  have gb (C) : (∫ x,G C x ∂μ) ≤ Real.exp (-(B/16)*C.card) := by
    rw [ge,integral_div]
    refine le_trans (div_le_div_of_nonneg_right (fb C) (Real.exp_pos _).le) ?_
    rw [←Real.exp_sub,show (B/16)*C.card-B/8*C.card=-(B/16)*C.card by ring]
  exact ⟨integrable_finsetSum (candidates i) (fun C _ => gi C),
    (integral_finsetSum (candidates i) (fun C _ => gi C)).trans_le
      ((sum_le_sum fun C _ => gb C).trans (candidate_sum i (by linarith)))⟩

private lemma priced {B : ℝ} (h : WitnessMoment μ d B) (hd : Measurable d)
    (hB : 80000 ≤ B) (i : Site m) (F : Data m → ℝ) (c : ℝ)
    (h₀ : 0 ≤ c) (hf : ∀ x, 0 ≤ F x) (hm : ∀ x, F x ≤ c*witnessCost B x i) :
    Integrable (fun x => F (d x)) μ ∧ (∫ x,F (d x) ∂μ) ≤ 2*c := by
  obtain ⟨hi,hk⟩ := h.cost hd hB i
  have hI := hi.const_mul c
  refine ⟨hI.mono' ((measurable_of_countable F).comp hd).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hf _)]; exact hm _), ?_⟩
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => hf _) hI
    (Eventually.of_forall fun _ => hm _)) ?_
  rw [integral_const_mul,mul_comm 2]
  exact mul_le_mul_of_nonneg_left hk h₀

private lemma witness_mag (d : Data m) (i : Site m) (l p : ℕ) (hp : 0 < p)
    (hB : 100000*((p:ℝ)+1) ≤ B) :
    (|(R d i:ℝ)|+|(Rl d i l:ℝ)|)^p ≤ witnessCost B d i := by
  have hu : (0:ℝ) ≤ if R d i = Rl d i l then 0 else (l:ℝ) := by split <;> positivity
  exact le_trans (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr hu))
    (witness_budget d i l p hp hB)

theorem WitnessMoment.global (h : WitnessMoment μ d B) (hd : Measurable d)
    (hp : 0 < p) (hB : 100000*((p:ℝ)+1) ≤ B) (i : Site m) :
    Integrable (fun x => |(R (d x) i : ℝ)|^p) μ ∧
      (∫ x, |(R (d x) i:ℝ)|^p ∂μ) ≤ 2 := by
  rw [←mul_one (2:ℝ)]
  refine priced h hd (by linarith [Nat.cast_nonneg (α:=ℝ) p]) i
    (fun x => |(R x i:ℝ)|^p) 1 zero_le_one (fun x => by positivity) ?_
  intro x
  rw [one_mul]
  exact le_trans (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) p)
    (witness_mag x i 0 p hp hB)

theorem WitnessMoment.truncated (h : WitnessMoment μ d B) (hd : Measurable d)
    (hp : 0 < p) (hB : 100000*((p:ℝ)+1) ≤ B) (i : Site m) (l : ℕ) :
    Integrable (fun x => |(Rl (d x) i l : ℝ)|^p) μ ∧
      (∫ x, |(Rl (d x) i l:ℝ)|^p ∂μ) ≤ 2 := by
  rw [←mul_one (2:ℝ)]
  refine priced h hd (by linarith [Nat.cast_nonneg (α:=ℝ) p]) i
    (fun x => |(Rl x i l:ℝ)|^p) 1 zero_le_one (fun x => by positivity) ?_
  intro x
  rw [one_mul]
  exact le_trans (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left (abs_nonneg _)) p)
    (witness_mag x i l p hp hB)

theorem WitnessMoment.error (h : WitnessMoment μ d B) (hd : Measurable d)
    (hp : 0 < p) (hB : 100000*((p:ℝ)+1) ≤ B) (i : Site m) (l : ℕ) :
    Integrable (fun x => |(R (d x) i:ℝ) - Rl (d x) i l|^p) μ ∧
      (∫ x, |(R (d x) i:ℝ) - Rl (d x) i l|^p ∂μ) ≤ 2*Real.exp (-(l:ℝ)) := by
  refine priced h hd (by linarith [Nat.cast_nonneg (α:=ℝ) p]) i
    (fun x => |(R x i:ℝ)-Rl x i l|^p) _ (Real.exp_pos _).le (fun x => by positivity) ?_
  intro x
  have h' := witness_budget x i l p hp hB
  by_cases he : R x i = Rl x i l
  · have hh : 0 ≤ witnessCost B x i := sum_nonneg fun _ _ => (Real.exp_pos _).le
    rw [he,sub_self,abs_zero,zero_pow hp.ne']
    exact mul_nonneg (Real.exp_pos _).le hh
  rw [ite_eq_right he] at h'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le)
  rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) p
end Debye.Lift
#print axioms Debye.Lift.WitnessMoment.global
#print axioms Debye.Lift.WitnessMoment.truncated
#print axioms Debye.Lift.WitnessMoment.error
