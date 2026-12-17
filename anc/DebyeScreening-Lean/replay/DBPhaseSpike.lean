import DBPhaseScalar
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace Debye.Recovery

/-! The two short-step orientations encounter opposite signs. In either
orientation, only one of the two exponential losses needs the short jitter.
The bound therefore factors into two summable radial envelopes. -/

def peak (α E r x : ℝ) := Real.exp (2*E) * (1 + 2*r/x)^α

def spike (α E r x : ℝ) : ℝ := if x ≤ 4*r then peak α E r x else (r/x)^3

def cap (α E : ℝ) := Real.exp (2*E) * (2 : ℝ)^α

def remote (D : ℝ) := (Real.cosh (2*D))^2 * (2*D)^3

variable {α E h r x y z t u v w a : ℝ}

lemma spike_nonneg (α E : ℝ) (hr : 0 < r) (hx : 0 < x) : 0 ≤ spike α E r x := by
  unfold spike peak
  split <;> positivity

lemma peak_anti (hα : 0 ≤ α) (E : ℝ) (hr : 0 < r) (hx : 0 < x) (hxz : x ≤ z) :
    peak α E r z ≤ peak α E r x := by
  unfold peak
  have hz := hx.trans_le hxz
  gcongr

lemma peak_le (hα : 0 ≤ α) (E : ℝ) (hr : 0 < r) (hx : 0 < x) :
    peak α E r x ≤ cap α E + spike α E r x := by
  unfold spike cap peak
  split
  · exact le_add_of_nonneg_left (by positivity)
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    gcongr; linarith [(div_le_one hx).mpr (show 2*r ≤ x by linarith)]

lemma remote_nonneg (h : 0 ≤ r) : 0 ≤ remote r := by
  unfold remote
  positivity

lemma cubic_peak {D U V : ℝ} (hd : 0 ≤ D) (hr : 0 < r) (hx : 0 < x) (hz : 0 < z)
    (hxf : 4*r ≤ x) (hzf : 4*r ≤ z)
    (hu : |U| ≤ D*(r/x)) (hv : |V| ≤ D*(r/z)) :
    |Real.sinh (U - V) - (U - V)| ≤ remote D * ((r/x)^3 + (r/z)^3) := by
  have hn := hr.le
  have h₀ := (abs_sub _ _).trans (add_le_add hu hv)
  have h₁ : |U-V| ≤ 2*D := by
    have h₂ := mul_le_of_le_one_right hd ((div_le_one hx).mpr (show r ≤ x by linarith))
    have h₃ := mul_le_of_le_one_right hd ((div_le_one hz).mpr (show r ≤ z by linarith))
    linarith
  refine (sinh_diff_cubic h₁).trans ?_
  unfold remote
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h₂ := le_max_left (r/x) (r/z)
  have h₃ := le_max_right (r/x) (r/z)
  have h₄ : |U-V| ≤ 2*D*max (r/x) (r/z) := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ hd, mul_le_mul_of_nonneg_left h₃ hd]
  refine (pow_le_pow_left₀ (abs_nonneg _) h₄ 3).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total (r/x) (r/z) with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)


lemma peak_le_pair (hα : 0 ≤ α) (E : ℝ) (hr : 0 < r) (hx : 0 < x) (hz : 0 < z)
    (h : x ≤ 4*r ∨ z ≤ 4*r) :
    peak α E r x ≤ spike α E r x + spike α E r z := by
  by_cases h₁ : x ≤ 4*r
  · refine le_add_of_le_of_nonneg ?_ (spike_nonneg α E hr hz)
    rw [spike, ite_eq_left h₁]
  · have h₂ := h.resolve_left h₁
    refine (peak_anti hα E hr hz (show z ≤ x by linarith)).trans ?_
    refine le_add_of_nonneg_of_le (spike_nonneg α E hr hx) ?_
    rw [spike, ite_eq_left h₂]

lemma Potential.flip (p : Potential α E h x u) (q : Potential α E h y v)
    (p' : Potential α E h z w) (q' : Potential α E h t a)
    (hp : 0 < h) (ha : 0 ≤ α) (he : 0 ≤ E)
    (hh : |x-y| ≤ 2*r) (hh' : |z-t| ≤ 2*r) :
    Real.exp (u-v-(w-a)) ≤ peak α E r x * peak α E r t := by
  rw [show u-v-(w-a) = u-v+(a-w) by ring, Real.exp_add]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le ?_
  · exact p.diff_bound (r:=r) q hp ha he (by linarith [(abs_le.mp hh).1])
  · exact q'.diff_bound (r:=r) p' hp ha he (by linarith [(abs_le.mp hh').2])
  · have hx := hp.trans_le p.cutoff
    have hr : 0 ≤ r := by linarith [abs_nonneg (x-y)]
    unfold peak; positivity

theorem pair_bound (p : Potential α E h x u) (q : Potential α E h y v)
    (p' : Potential α E h z w) (q' : Potential α E h t a)
    (hp : 0 < h) (ha : 0 ≤ α) (he : 0 ≤ E) (hs : h ≤ r)
    (hh : |x-y| ≤ 2*r) (hh' : |z-t| ≤ 2*r) :
    |Real.sinh (u-v-(w-a)) - (u-v-(w-a))| ≤
      (spike α E r x + spike α E r z) *
      (remote (4*α+3*E) + 2*cap α E + spike α E r y + spike α E r t) := by
  have hx := hp.trans_le p.cutoff
  have hz := hp.trans_le p'.cutoff
  have hy := hp.trans_le q.cutoff
  have ht := hp.trans_le q'.cutoff
  have hr := hp.trans_le hs
  have hn := add_nonneg (spike_nonneg α E hr hx) (spike_nonneg α E hr hz)
  have hd : 0 ≤ 4*α+3*E := by positivity
  by_cases h : x ≤ 4*r ∨ z ≤ 4*r
  · have hb := peak_le_pair ha E hr hx hz h
    have hb' := peak_le_pair ha E hr hz hx h.symm
    rw [add_comm (spike α E r z)] at hb'
    refine (sinh_diff_exp _).trans ?_
    rw [neg_sub]
    have h₁ := p.flip q p' q' hp ha he hh hh'
    have h₂ := p'.flip q' p q hp ha he hh' hh
    have h₃ := mul_le_mul hb (peak_le ha E hr ht) (show 0 ≤ peak α E r t by
      unfold peak; positivity) hn
    have h₄ := mul_le_mul hb' (peak_le ha E hr hy) (show 0 ≤ peak α E r y by
      unfold peak; positivity) hn
    refine (add_le_add (h₁.trans h₃) (h₂.trans h₄)).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [remote_nonneg hd]) hn
  · rw [not_or] at h
    have h₁ := p.diff_small q hp ha he hs hh (le_of_not_ge h.1)
    have h₂ := p'.diff_small q' hp ha he hs hh' (le_of_not_ge h.2)
    refine (cubic_peak hd hr hx hz (le_of_not_ge h.1) (le_of_not_ge h.2) h₁ h₂).trans ?_
    rw [mul_comm, spike, ite_eq_right h.1, spike, ite_eq_right h.2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₃ : 0 ≤ cap α E := by unfold cap; positivity
    linarith [spike_nonneg α E hr hy, spike_nonneg α E hr ht]

end Debye.Recovery
