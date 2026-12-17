import DBBLPath
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace Debye.GBL
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : ℝ → E → ℝ} {g : ℝ → E → StrongDual ℝ E} {d : ℝ → E → ℝ}

lemma Nice.chain (ha : Nice f g d) (u v : ℝ → ℝ)
    (hd : ∀ t x, HasDerivAt u (v (f t x)) (f t x))
    (hc : ∀ t, Continuous (fun x => v (f t x)))
    (hb : ∀ M:ℝ, 0 < M → ∃ B:ℝ, 0 < B ∧ ∀ t x, ‖f t x‖ ≤ M →
      ‖u (f t x)‖ ≤ B ∧ ‖v (f t x)‖ ≤ B) :
    Nice (fun t x => u (f t x)) (fun t x => v (f t x) • g t x)
      (fun t x => v (f t x) * d t x) := by
  obtain ⟨M,hm⟩ := ha.bounded
  have mp := (hm 0).1.pos
  obtain ⟨B,hp,hB⟩ := hb M mp
  have hu (t:ℝ) (x:E) : HasFDerivAt (fun y => u (f t y)) (v (f t x) • g t x) x :=
    (hd t x).comp_hasFDerivAt x ((hm t).1.der x)
  refine ⟨⟨B+B*M,?_⟩,fun t x => (hd t x).comp t (ha.diff t x), fun t =>
    (hc t).measurable.mul (ha.meas t)⟩
  intro t
  have hg := (hm t).1.contD
  have hv := hc t
  refine ⟨⟨continuous_iff_continuousAt.mpr (fun x => (hu t x).continuousAt),hv.smul hg,
    hu t, fun x => (hB t x ((hm t).1.bd x)).1.trans (by nlinarith),?_,by positivity⟩,?_⟩
  · intro x
    rw [norm_smul]
    exact (mul_le_mul (hB t x ((hm t).1.bd x)).2 ((hm t).1.bdD x)
      (norm_nonneg _) hp.le).trans (le_add_of_nonneg_left hp.le)
  · intro x
    rw [norm_mul]
    refine (mul_le_mul (hB t x ((hm t).1.bd x)).2 ((hm t).2 x)
      (norm_nonneg _) hp.le).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le) (by positivity)

omit [BorelSpace E] in
lemma Nice.ct (ha : Nice f g d) (t:ℝ) : Continuous (f t) := by
  obtain ⟨_,hh⟩ := ha.bounded
  exact (hh t).1.cont

lemma Nice.log (ha : Nice f g d) {c : ℝ} (hc : 0 < c) (he : ∀ t x, c ≤ f t x) :
    Nice (fun t x => Real.log (f t x)) (fun t x => (f t x)⁻¹ • g t x)
      (fun t x => (f t x)⁻¹ * d t x) := by
  apply ha.chain Real.log Inv.inv (fun t x => Real.hasDerivAt_log (hc.trans_le (he t x)).ne')
    (fun t => (ha.ct t).inv₀ fun x => (hc.trans_le (he t x)).ne')
  intro M hp
  refine ⟨M+|Real.log c|+c⁻¹,by positivity,fun t x h => ?_⟩
  have h₁ := he t x
  have h₂ := hc.trans_le h₁
  rw [Real.norm_eq_abs,abs_of_pos h₂] at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h₂),abs_le]
  have ok : 0 ≤ c⁻¹ := by positivity
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith [Real.log_le_log hc h₁,neg_le_abs (Real.log c)]
  · linarith [Real.log_le_sub_one_of_pos h₂,abs_nonneg (Real.log c)]
  · linarith [one_div_le_one_div_of_le hc h₁,abs_nonneg (Real.log c),
      one_div c, one_div (f t x)]

lemma Nice.exp (ha : Nice f g d) :
    Nice (fun t x => Real.exp (f t x)) (fun t x => Real.exp (f t x) • g t x)
      (fun t x => Real.exp (f t x) * d t x) := by
  apply ha.chain Real.exp Real.exp (fun _ _ => Real.hasDerivAt_exp _) (fun t => (ha.ct t).rexp)
  intro M _
  refine ⟨Real.exp M,Real.exp_pos _, fun t x h => ?_⟩
  rw [Real.norm_eq_abs] at h
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact ⟨Real.exp_le_exp.mpr (le_of_abs_le h),Real.exp_le_exp.mpr (le_of_abs_le h)⟩

lemma Nice.scal (ha : Nice f g d) (c:ℝ) :
    Nice (fun t x => c * f t x) (fun t x => c • g t x)
      (fun t x => c * d t x) := by
  apply ha.chain (fun y => c*y) (fun _ => c) (by
    intro t x; simpa using (hasDerivAt_id' (f t x)).const_mul c) (fun _ => continuous_const)
  intro M hp
  refine ⟨1+‖c‖+‖c‖*M,by positivity,fun t x h => ?_⟩
  rw [norm_mul]
  exact ⟨(mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity)),
    by nlinarith [norm_nonneg c]⟩

omit [BorelSpace E] in
lemma nice_add {f' : ℝ → E → ℝ} {g' : ℝ → E → StrongDual ℝ E} {d' : ℝ → E → ℝ}
    (ha : Nice f g d) (hb : Nice f' g' d') :
    Nice (fun t x => f t x + f' t x) (fun t x => g t x + g' t x)
      (fun t x => d t x + d' t x) := by
  obtain ⟨M,hm⟩ := ha.bounded
  obtain ⟨N,hn⟩ := hb.bounded
  refine ⟨⟨M+N,?_⟩,fun t x => (ha.diff t x).add (hb.diff t x),
    fun t => (ha.meas t).add (hb.meas t)⟩
  intro t
  have h := (hm t).1; have k := (hn t).1
  refine ⟨⟨h.cont.add k.cont,h.contD.add k.contD,fun x => (h.der x).fun_add (k.der x),
    fun x => (norm_add_le _ _).trans (add_le_add (h.bd x) (k.bd x)),
    fun x => (norm_add_le _ _).trans (add_le_add (h.bdD x) (k.bdD x)),add_pos h.pos k.pos⟩,?_⟩
  intro x
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((hm t).2 x) ((hn t).2 x))

omit [BorelSpace E] in
lemma nice_sum {ι : Type} {f : ι → ℝ → E → ℝ} {g : ι → ℝ → E → StrongDual ℝ E}
    {d : ι → ℝ → E → ℝ} (h : ∀ i, Nice (f i) (g i) (d i)) (s : Finset ι) :
    Nice (fun t x => ∑ i ∈ s, f i t x) (fun t x => ∑ i ∈ s, g i t x)
      (fun t x => ∑ i ∈ s,d i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨⟨1,fun t => ⟨⟨continuous_const,continuous_const,fun x => hasFDerivAt_const _ _,
      fun x => by simp,fun x => by simp,one_pos⟩,fun x => by simp; positivity⟩⟩,
      fun t x => hasDerivAt_const _ _, fun t => measurable_const⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact nice_add (h i) ih

end Debye.GBL

