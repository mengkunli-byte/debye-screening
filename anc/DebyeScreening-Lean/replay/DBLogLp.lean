import DBLogFubini

/-! The mixed, unequal-radius Lᵖ integral is at most the arithmetic mean
of the two equal-radius Lᵖ integrals, by representing a power using
frequency √p instead of applying Hölder to the original phases. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Radial
open Grid Contour Onsager
variable {a b d p : ℝ} {Q : Square} {w : Wall}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}

def signal (Q : Square) (X : Ω → Probe → ℝ) (d p a : ℝ) :=
  output Q X (fun _ => 1) (Real.sqrt p) a ((a^(-d))^p)

def moment (Q : Square) (μ : Measure Ω) (X : Ω → Probe → ℝ) (d p a b : ℝ) :=
  ∫ z, ‖edge μ X d a b z‖^p ∂rect Q a b

lemma moment_pair (hg : GaussianBox w Q d μ X) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    Integrable (fun ω => signal Q X d p a ω * star (signal Q X d p b ω)) μ ∧
    (∫ ω, signal Q X d p a ω * star (signal Q X d p b ω) ∂μ) =
      (moment Q μ X d p a b : ℂ) := by
  have h := pair_fubini hg ha hb (f:=fun _ => 1) (L:=1)
    measurable_const (fun _ => by simp) (Real.sqrt p) ((a^(-d))^p) ((b^(-d))^p)
  refine ⟨h.1, h.2.trans ?_⟩
  refine Eq.trans ?_ (integral_ofReal (𝕜:=ℂ) (μ:=rect Q a b) (f:=fun z => ‖edge μ X d a b z‖^p))
  apply integral_congr_ae
  filter_upwards [rect_inside Q a b] with z hz
  change _ = ((‖edge μ X d a b (z.1,z.2)‖^p : ℝ) : ℂ)
  simp only [times,star_one,mul_one,one_mul,edge_power hg ha hb hz.1 hz.2 hp,
    Real.mul_rpow (show 0 ≤ a^(-d) by positivity) (show 0 ≤ b^(-d) by positivity)]

lemma moment_pair_real (hg : GaussianBox w Q d μ X) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    Integrable (fun ω => (signal Q X d p a ω * star (signal Q X d p b ω)).re) μ ∧
    (∫ ω, (signal Q X d p a ω * star (signal Q X d p b ω)).re ∂μ) =
      moment Q μ X d p a b := by
  obtain ⟨hi,he⟩ := moment_pair hg ha hb hp
  exact ⟨hi.re,(integral_re hi).trans (by rw [he];rfl)⟩

lemma real_pair (x y : ℂ) :
    2 * (x*star y).re ≤ (x*star x).re + (y*star y).re := by
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  linarith only [sq_nonneg (x.re-y.re),sq_nonneg (x.im-y.im)]

theorem moment_mixed (hg : GaussianBox w Q d μ X) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    2 * moment Q μ X d p a b ≤ moment Q μ X d p a a + moment Q μ X d p b b := by
  obtain ⟨ha',he⟩ := moment_pair_real hg ha ha hp
  obtain ⟨hb',hf⟩ := moment_pair_real hg hb hb hp
  obtain ⟨hab,hg'⟩ := moment_pair_real hg ha hb hp
  rw [← he,← hf,← hg',← integral_const_mul,← integral_add ha' hb']
  exact integral_mono (hab.const_mul 2) (ha'.add hb') (fun _ => real_pair _ _)

lemma moment_same (Q : Square) (μ : Measure Ω) (X : Ω → Probe → ℝ) (d p a : ℝ) :
    moment Q μ X d p a a =
      ∫ y, ‖circleKernel μ X d a ![true,false] y‖^p ∂cores Q a 2 := by
  have := Q.core_finite a
  have h := measurePreserving_finTwoArrow (volume.restrict (Q.core a))
  rw [moment,rect,← h.integral_comp']
  apply integral_congr_ae
  exact ae_of_all _ (fun y => congrArg (fun z : ℂ => ‖z‖^p) (edge_same μ X d a y))

theorem mixed_Lp (hg : GaussianBox w Q d μ X) (ha : 0 < a) (hb : 0 < b)
    (har : a ≤ Q.radius) (hbr : b ≤ Q.radius)
    (hd : 0 < d) (hp : 0 < p) (hq : d*p < 1) :
    moment Q μ X d p a b ≤ coeff (uvCost d (d*p) p Q) (d/(d*p)*p) 2 := by
  have h := moment_mixed hg ha hb hp
  rw [moment_same,moment_same] at h
  linarith only [h,hg.kernel_Lp hd ha har ![true,false] hp le_rfl hq,
    hg.kernel_Lp hd hb hbr ![true,false] hp le_rfl hq]

end Debye.Radial
#print axioms Debye.Radial.mixed_Lp
