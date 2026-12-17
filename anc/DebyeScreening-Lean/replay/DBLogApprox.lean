import DBLogEstimate

/-! Explicit uniform approximation to the logarithmic kernel. -/
open MeasureTheory Set
noncomputable section
namespace Debye.Radial

variable {a b δ r : ℝ}

def cpx (x : Plane) : ℂ := ⟨x.1,x.2⟩

lemma sep_dist (x y : Plane) : sep x y = dist (cpx x) (cpx y) := by
  simp [sep,Complex.dist_eq,Complex.norm_def,Complex.normSq_apply,cpx,pow_two]

lemma sep_tri (x y z : Plane) : sep x z ≤ sep x y + sep y z := by
  simp only [sep_dist]; exact dist_triangle _ _ _

lemma sep_symm (x y : Plane) : sep x y = sep y x := by rw [sep_dist,sep_dist,dist_comm]

lemma sep_pt (x : Plane) (hr : 0 < r) (θ : ℝ) : sep (pt x r θ) x = r :=
  sep_pol x (r,θ) hr

lemma inv_int (ha : 0 < a) (h : a ≤ b) :
    IntervalIntegrable (fun t => 1/t) volume a b :=
  (continuousOn_const.div continuousOn_id (fun _ ht => (ha.trans_le ht.1).ne')).intervalIntegrable_of_Icc h

lemma profile_behind (ha : 0 < a) (hδ : 0 < δ) (har : a ≤ r) (hrb : r ≤ b) :
    0 ≤ Real.log (b/r) - profile a b δ r := by
  rw [sub_nonneg,← integral_one_div_of_pos (ha.trans_le har) (ha.trans_le (har.trans hrb))]
  exact intervalIntegral.integral_mono_on hrb
    ((slope_smooth ha hδ b).continuous.intervalIntegrable _ _)
    (inv_int (ha.trans_le har) hrb)
    fun t ht => div_le_div_of_nonneg_right (gate_le a b δ t) (ha.le.trans (har.trans ht.1))

lemma profile_est (ha : 0 < a) (hδ : 0 < δ) (hab : a+δ ≤ b-δ) (hrb : r ≤ b) :
    |profile a b δ r - (Real.log b - Real.log (max a r))| ≤ 2*δ*(1/a) := by
  have hab' : a ≤ b := by linarith
  have hrs : profile a b δ r = profile a b δ (max a r) := by
    rcases le_total r a with h|h
    · rw [max_eq_left h]; exact profile_left ha hδ h
    · rw [max_eq_right h]
  let s := max a r
  have ha' : a ≤ s := le_max_left _ _
  have hb' : s ≤ b := max_le hab' hrb
  have hs := ha.trans_le ha'
  rw [hrs,← Real.log_div (ha.trans_le hab').ne' hs.ne', abs_sub_comm,abs_of_nonneg
      (profile_behind ha hδ ha' hb'),
    ← integral_one_div_of_pos hs (ha.trans_le hab'),profile,
    ← intervalIntegral.integral_sub (inv_int hs hb')
      ((slope_smooth ha hδ b).continuous.intervalIntegrable _ _)]
  have hc : ContinuousOn (fun t => 1/t - slope a b δ t) (Icc a b) :=
    (continuousOn_const.div continuousOn_id (fun _ ht => (ha.trans_le ht.1).ne')).sub
      (slope_smooth ha hδ b).continuous.continuousOn
  have hh (t : ℝ) (ht : a ≤ t) : 0 ≤ 1/t - slope a b δ t :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right (gate_le _ _ _ _) (ha.le.trans ht))
  have hn : 0 ≤ᵐ[volume.restrict (Ioc a b)] (fun t => 1/t - slope a b δ t) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hh t ht.1.le
  refine (intervalIntegral.integral_mono_interval ha' hb' le_rfl hn
    (hc.intervalIntegrable_of_Icc hab')).trans ((le_abs_self _).trans ?_)
  apply collar hc hδ hab
  · intro t ht
    rw [abs_of_nonneg (hh t ht.1)]
    exact (sub_le_self _ (slope_nonneg ha hδ _ _)).trans (one_div_le_one_div_of_le ha ht.1)
  · intro t ht
    rw [slope, gate_mid hδ ht.1 ht.2, sub_self]

lemma profile_small (ha : 0 < a) (hδ : 0 < δ)
    {h : ℝ} (hh : 0 < h) (hah : a ≤ h) (hhb : h ≤ b) (hr : h ≤ r) :
    |profile a b δ r| ≤ (b-h)/h := by
  by_cases hb : b ≤ r
  · rw [profile_right hδ hb, abs_zero]; exact div_nonneg (sub_nonneg.mpr hhb) hh.le
  have hm : profile a b δ r ≤ profile a b δ h :=
    intervalIntegral.integral_mono_interval hr (le_of_not_ge hb) le_rfl
      (Filter.Eventually.of_forall fun x => slope_nonneg ha hδ b x)
      ((slope_smooth ha hδ _).continuous.intervalIntegrable _ _)
  have hn : 0 ≤ profile a b δ r :=
    intervalIntegral.integral_nonneg (le_of_not_ge hb) (fun x _ => slope_nonneg ha hδ b x)
  rw [abs_of_nonneg hn,sub_div,div_self hh.ne']
  exact hm.trans ((sub_nonneg.mp (profile_behind ha hδ hah hhb)).trans
    (Real.log_le_sub_one_of_pos (div_pos (hh.trans_le hhb) hh)))

end Debye.Radial
