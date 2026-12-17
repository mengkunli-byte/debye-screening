import DBPotKernel
import DBPotRL

/-! # Direction-free asymptotic of the infinite square lattice potential
The horizontal oscillatory error is handled by Riemann--Lebesgue, and the
vertical tail by ordinary dominated convergence. The constant is the same
for every vessel, mesh sequence and pair of distinct limiting points. -/
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Debye.Pot

lemma error_le (x y : ℝ) : |error x y| ≤ (∫ t in Ioi 0, ‖rem |y| t‖) := by
  rw [error, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (err_int x y).norm (rem_int (abs_nonneg y)).norm
  intro t
  dsimp only
  rw [norm_mul,Real.norm_eq_abs (cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

lemma error_bound (x y : ℝ) : |error x y| ≤ ∫ t in Ioi 0, major t :=
  (error_le x y).trans
    (integral_mono_ae (rem_int (abs_nonneg y)).norm major_int (rem_abs (abs_nonneg y)))

lemma error_abs (x y : ℝ) : error |x| y = error x y := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  · simp [error,abs_of_nonpos hx]

lemma error_small {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (x y : ℤ), B ≤ max |(x:ℝ)| |(y:ℝ)| →
       |error x y| < ε := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (rem_vanish.eventually (gt_mem_nhds he))
  obtain ⟨m,hm⟩ := exists_nat_gt b
  have hs : ∀ᶠ a : ℝ in atTop, ∀ y ∈ Finset.Icc (-(m:ℤ)) (m:ℤ),
      |error a y| < ε := by
    rw [eventually_all_finset]
    intro y _
    have hd := (positive_RL (rem_int (abs_nonneg (y:ℝ)))).abs
    rw [abs_zero] at hd
    exact hd.eventually (gt_mem_nhds he)
  obtain ⟨a,ha⟩ := eventually_atTop.1 hs
  refine ⟨max 1 (max a b),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x y hh
  by_cases hy : b ≤ |(y:ℝ)|
  · exact (error_le _ _).trans_lt (hb _ hy)
  have ht : |(y:ℝ)| ≤ m := le_trans (le_of_not_ge hy) hm.le
  have hl : y ∈ Finset.Icc (-(m:ℤ)) (m:ℤ) := by
    rw [Finset.mem_Icc]
    exact_mod_cast (abs_le.mp ht)
  have hax : a ≤ |(x:ℝ)| := by
    rcases le_max_iff.mp hh with h|h
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans h)
    · exact False.elim (hy ((le_max_right _ _).trans ((le_max_right _ _).trans h)))
  rw [← error_abs]
  exact ha _ hax _ hl

def physical (h x y : ℝ) := kernel x y + log h - drift

@[simp] lemma physical_zero (h : ℝ) : physical h 0 0 = log h - drift := by
  rw [physical,zero,zero_add]

lemma physical_lap (h : ℝ) (x y : ℤ) :
    4*physical h x y - (physical h (x+1) y + physical h (x-1) y) -
      (physical h x (y+1) + physical h x (y-1)) =
        if x=0 ∧ y=0 then -2*π else 0 := by
  unfold physical; linarith only [lap x y]

lemma physical_split (x y : ℝ) {h : ℝ} (hh : 0 < h) :
    physical h x y = log ((h+|h*y|)^2+(h*x)^2)/2 - error x y := by
  have hp : 0 < (1+|y|)^2+x^2 := by positivity
  unfold physical
  rw [kernel_split,abs_mul,abs_of_pos hh,
    show (h+h*|y|)^2+(h*x)^2=h^2*((1+|y|)^2+x^2) by ring,
    log_mul (by positivity) hp.ne',log_pow,Nat.cast_ofNat]
  ring

theorem scaling {I : Type*} {l : Filter I} {x y : I → ℤ}
    {h : I → ℝ} {u v : ℝ}
    (hh : Tendsto h l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < h i)
    (hx : Tendsto (fun i => h i * (x i:ℝ)) l (𝓝 u))
    (hy : Tendsto (fun i => h i * (y i:ℝ)) l (𝓝 v))
    (hne : 0 < u^2+v^2) :
    Tendsto (fun i => physical (h i) (x i) (y i)) l (𝓝 (log (u^2+v^2)/2)) := by
  have hu : 0 < max |u| |v| := by
    by_contra! hn
    have := max_le_iff.mp hn
    have hi := abs_nonpos_iff.mp this.1
    have hj := abs_nonpos_iff.mp this.2
    simp [hi,hj] at hne
  have hv : Tendsto (fun i => error (x i) (y i)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨B,_,hB⟩ := error_small he
    have hc := (hx.abs.max hy.abs).eventually (lt_mem_nhds (half_lt_self hu))
    have hd := (hh.mul_const B).eventually
      (gt_mem_nhds (show 0*B < max |u| |v| / 2 by linarith))
    filter_upwards [hp,hc,hd] with i hi hc hd
    rw [Real.dist_eq,sub_zero]
    apply hB
    change max |u| |v|/2 < max |h i * (x i:ℝ)| |h i * (y i:ℝ)| at hc
    rw [abs_mul,abs_mul,abs_of_pos hi,← mul_max_of_nonneg _ _ hi.le] at hc
    exact le_of_mul_le_mul_left ((lt_trans hd hc).le) hi
  have hg := ((hh.add hy.abs).pow 2).add (hx.pow 2)
  rw [zero_add,sq_abs,add_comm] at hg
  have hq := ((hg.log hne.ne').div_const 2).sub hv
  rw [sub_zero] at hq
  exact hq.congr' (hp.mono fun i hi => (physical_split _ _ hi).symm)

end Debye.Pot
