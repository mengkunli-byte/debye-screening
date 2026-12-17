import DBUvProd
import DBCircleLimit
/-! # Uniform exponential integrability of continuum regularizations
The construction has no estimates on off-core evaluations as hypotheses.
The conclusion holds for all three walls and all real exponential parameters. -/
open Filter Topology MeasureTheory Real Finset
noncomputable section
namespace Debye
open Grid Onsager Contour
variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Probe → ℝ} {V : Ω → Weight → ℂ}
  {b : Wall} {Q : Square} {d ε L q : ℝ}

lemma GaussianBox.cut_moments (hg : GaussianBox b Q d μ X)
    (hd : 0 < d) (hq : d < q) (hq1 : q < 1)
    (he : 0 < ε) (hr : ε ≤ Q.radius) (w : Weight) (hL : ∀ y, ‖w y‖ ≤ L) :
    Moments (cutLaw Q d ε μ X) w
      ((2*Q.radius)^2*(L*Shell.baseCost d Q.radius (loss d))*(rowCost q+1)^(d/q)) (d/q) := by
  have := hg.cut_prob he
  have hc : 0 ≤ Shell.baseCost d Q.radius (loss d) := by
    have := Q.pos; unfold Shell.baseCost; positivity
  have hn : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  intro k
  constructor
  · have hh := (hg.cut_exp he).moment (diagonalSign k) (fun _ => w)
    rw [show vertexProd (diagonalSign k) (fun _ => w) =
      (fun x : Sample => ((‖x.2 w‖^(2*k):ℝ):ℂ)) from funext (diagonal k w)] at hh
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hh.norm
  · rw [← moment_identity]
    simp only [charMixed,probeMix,univ_eq_empty,sum_empty,phase_zero,one_mul]
    rw [hg.circle_prod he, two_mul k]
    obtain ⟨a,n,h⟩ := choose_scale he hr
    have hq0 := hd.trans hq
    refine integrated h hq0 hq1 (by positivity) (by positivity) ((div_lt_one hq0).mpr hq).le _ ?_
    intro y hy x hx
    rw [norm_mul,mul_pow,mul_assoc]
    apply mul_le_mul _ (circle_bound_all hg _ h hx hy hd hq0) (norm_nonneg _) (by positivity)
    rw [markedWeight,norm_prod]
    simpa only [signed_norm,prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s:=univ) (fun i _ => norm_nonneg (w (y i))) (fun i _ => hL (y i))

theorem GaussianBox.cut_uniform (hg : GaussianBox b Q d μ X) (hd : 0 < d) (hd1 : d < 1) :
    UniformVertexExp (fun ε => cutLaw Q d ε μ X) (𝓝[>] 0) := by
  intro w t ht
  obtain ⟨q,hq,hq1⟩ := exists_between hd1
  obtain ⟨L,hL⟩ := w.bdd
  let C := (2*Q.radius)^2*(L*Shell.baseCost d Q.radius (loss d))*(rowCost q+1)^(d/q)
  have hc : 0 ≤ C := by
    have := Q.pos
    have := rowCost_pos hq1
    have := (norm_nonneg _).trans (hL 0)
    unfold C Shell.baseCost
    positivity
  refine ⟨expBound C (d/q) t, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds Q.pos)] with ε he hr
  have := hg.cut_prob he
  exact (hg.cut_moments hd hq hq1 he (le_of_lt hr) w hL).exp hc
    ((div_lt_one (hd.trans hq)).mpr hq) ht

theorem GaussianBox.raw_exp (hg : GaussianBox b Q d μ X) (hv : VertexLimit Q d μ X V)
    (hd : 0 < d) (hd1 : d < 1) : HasVertexExp (μ.map (rawSample X V)) := by
  have hi : ∀ i, IsProbabilityMeasure (cutLaw Q d (smallRadius i) μ X) :=
    fun i => hg.cut_prob (smallRadius_pos i)
  have := hg.raw_prob hv
  have h : JointAlong atTop (fun i => cutLaw Q d (smallRadius i) μ X)
      (μ.map (rawSample X V)) .D :=
    fun n k f w hf G hc hb => (hg.joint_cut hv n k f w hf G hc hb).comp smallRadius_tendsto
  apply h.hasExp
  intro w t ht
  obtain ⟨C,hC⟩ := hg.cut_uniform hd hd1 w t ht
  exact ⟨C,smallRadius_tendsto.eventually hC⟩

end Debye
