import DBAngleRim

/-! The costs are uniform in the cutoff index, with the physical vessel
fixed first. Boundary touching tests are included, not sampled pointwise. -/
open MeasureTheory Filter Topology Set Finset
open scoped Classical
noncomputable section
namespace Debye.Angular
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
    {V : Ω → Weight → ℂ} {Q R : Square} {b : Wall} {d ε z M : ℝ}
    {k : ℕ} {w : Fin k → Weight}

lemma cap (z : ℝ) (w : Fin k → Weight) :
    ∃ M : ℝ,|z| ≤ M ∧ ∀ i y, ‖w i y‖ ≤ M := by
  choose C hC using fun i => (w i).bdd
  have hc (i) : 0 ≤ C i := (norm_nonneg _).trans (hC i 0)
  exact ⟨|z| + ∑ i,C i,le_add_of_nonneg_right (sum_nonneg fun i _ => hc i),fun i y =>
    (hC i y).trans ((single_le_sum (fun j _ => hc j) (mem_univ i)).trans
      (le_add_of_nonneg_left (abs_nonneg _)))⟩

def boxCost (R : Square) (d ε : ℝ) (w : Fin k → Weight) (X : Ω → Probe → ℝ) (x : Ω) :=
  Real.exp (totalMark w (cut R d ε (X x)))

lemma box_budget (hg : GaussianBox b R d μ X) (hv : VertexLimit R d μ X V)
    (hd : 0 < d) (hd1 : d < 1) (z : ℝ) (w : Fin k → Weight) :
    ∃ C : ℝ,∀ᶠ i in atTop,
      Integrable (boxCost R d (smallRadius i) w X) (μ.tilted (t R d (smallRadius i) z X)) ∧
      (∫ x, boxCost R d (smallRadius i) w X x ∂μ.tilted (t R d (smallRadius i) z X)) ≤ C := by
  let P := Drive.full R z
  have hn : ∀ i,IsProbabilityMeasure (cutLaw R d (smallRadius i) μ X) :=
    fun i => hg.cut_prob (smallRadius_pos i)
  have : ∀ i, IsProbabilityMeasure (P.run (cutLaw R d (smallRadius i) μ X)) :=
    fun i => P.prob (hg.cut_exp (smallRadius_pos i))
  obtain ⟨C,hC⟩ := ExpMark.exp_total (P.converge hg hv hd hd1).2 w 1 zero_lt_one
  refine ⟨C,?_⟩
  filter_upwards [hC] with i hi
  have he := smallRadius_pos i
  have hm := (totalMark_meas w).exp.aestronglyMeasurable
    (μ:=P.run (cutLaw R d (smallRadius i) μ X))
  simp only [one_mul] at hi
  rw [P.cut_eq hg he,← t_eq R d z he X] at hi hm
  rwa [integrable_map_measure hm (hg.cut_meas he).aemeasurable,
    integral_map (hg.cut_meas he).aemeasurable hm] at hi

lemma transition (hg : GaussianBox b R d μ X) (he : 0 < ε) (hs : ε < Q.radius)
    (ho : Outer Q R) (hz : |z| ≤ M) (s : Fin k → Bool)
    (hw : ∀ i y, y ∉ Q.inside → w i y = 0) (hM : ∀ i y, ‖w i y‖ ≤ M)
    (h1 : delta Q d ε M ≤ 1/4)
    (hi : Integrable (boxCost R d ε w X) (μ.tilted (t R d ε z X))) :
    |(∫ x,product Q d ε s w X x ∂μ.tilted (r b Q R d ε z X)) -
      ∫ x,product R d ε s w X x ∂μ.tilted (t R d ε z X)| ≤
      2 * delta Q d ε M * (3*(2^k-1)+4) *
        ∫ x,boxCost R d ε w X x ∂μ.tilted (t R d ε z X) := by
  have := hg.1
  have := isProbabilityMeasure_tilted (t_int hg he z)
  have hh : Measurable (r b Q R d ε z X - t R d ε z X) := by
    apply Measurable.sub _ (pot_meas hg he z _)
    unfold r
    split <;> exact pot_meas hg he z _
  have hδ : 0 ≤ delta Q d ε M := by
    have := width_nonneg Q
    have := (abs_nonneg _).trans hz
    unfold delta
    positivity
  have hA : 0 ≤ (2:ℝ)^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have h := ratio_error hh (prod_meas hg he R s w) (prod_meas hg he Q s w) hi
    (fun x => (Complex.abs_re_le_norm _).trans (vertexProd_abs s w _)) hA hδ h1
    (t_control hg he hs hz) (prod_control hg he hs ho s hw hM hδ (by linarith))
  rwa [tilted_tilted (t_int hg he z),add_sub_cancel] at h

lemma marks_full (hg : GaussianBox b R d μ X) (hv : VertexLimit R d μ X V)
    (hd : 0 < d) (hd1 : d < 1) (z : ℝ) (s : Fin k → Bool) (w : Fin k → Weight) :
    Tendsto (fun i => ∫ x,product R d (smallRadius i) s w X x
      ∂μ.tilted (t R d (smallRadius i) z X)) atTop
      (𝓝 (Marks.mean s w ((μ.map (rawSample X V)).tilted (perturbVertex z R.window)))) := by
  rw [←Drive.run_single _ z (Drive.win R)]
  exact ((Drive.full R z).marks hg hv hd hd1 s w).congr (fun i => by
    rw [t_eq R d z (smallRadius_pos i)])

theorem marks_inner (hg : GaussianBox b R d μ X) (hv : VertexLimit R d μ X V)
    (hd : 0 < d) (hd1 : d < 1) (z : ℝ) (ho : Outer Q R)
    (s : Fin k → Bool) (hw : ∀ i y, y ∉ Q.inside → w i y = 0) :
    Tendsto (fun i => ∫ x,product Q d (smallRadius i) s w X x
      ∂μ.tilted (r b Q R d (smallRadius i) z X)) atTop
      (𝓝 (Marks.mean s w ((μ.map (rawSample X V)).tilted (perturbVertex z R.window)))) := by
  obtain ⟨M,hz,hM⟩ := cap z w
  obtain ⟨C,hC⟩ := box_budget hg hv hd hd1 z w
  have hs : Tendsto smallRadius atTop (𝓝 0) := smallRadius_tendsto.mono_right nhdsWithin_le_nhds
  have hδ : Tendsto (fun i => delta Q d (smallRadius i) M) atTop (𝓝 0) := by
    have hh := (hs.rpow_const (p:=1-d) (.inr (sub_nonneg.mpr hd1.le))).mul_const (width Q*M)
    simpa only [delta,Real.zero_rpow (sub_pos.mpr hd1).ne',zero_mul] using hh
  have hu := (((hδ.const_mul 2).mul_const (3*((2:ℝ)^k-1)+4)).mul_const C)
  simp only [mul_zero,zero_mul] at hu
  have hl := marks_full hg hv hd hd1 z s w
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hsum := hu.add (tendsto_iff_dist_tendsto_zero.mp hl)
  rw [zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hsum
  filter_upwards [hC, hs.eventually (gt_mem_nhds Q.pos),
    hδ.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with i hi he h1
  refine (dist_triangle _ _ _).trans (add_le_add ?_ le_rfl)
  rw [Real.dist_eq]
  refine (transition hg (smallRadius_pos i) he ho hz s hw hM h1.le hi.1).trans ?_
  have hpos := (abs_nonneg _).trans hz
  have ha := width_nonneg Q
  have hb := sub_nonneg.mpr (one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=k))
  have hc := smallRadius_pos i
  exact mul_le_mul_of_nonneg_left hi.2 (by unfold delta;positivity)

end Debye.Angular
