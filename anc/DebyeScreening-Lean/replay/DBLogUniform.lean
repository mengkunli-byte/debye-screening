import DBLogLp
import DBPlasmaConfig
import DBPlasmaVitali

/-! A nonconstructive choice of a valid, disjoint reference radius at each
off-diagonal pair. Its measurability is not needed: the kernel stabilizes
exactly at every sufficiently small pair of cutoffs. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Radial
open Grid Contour Onsager
variable {a b r d p : ℝ} {Q : Square} {w : Wall}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}

def valid (Q : Square) (z : Plane × Plane) (r : ℝ) : Prop :=
  0 < r ∧ z.1 ∈ Q.core r ∧ z.2 ∈ Q.core r ∧ 2*r ≤ sep z.1 z.2

def radius (Q : Square) (z : Plane × Plane) : ℝ :=
  Classical.epsilon (valid Q z)

lemma valid_ae (Q : Square) : ∀ᵐ z ∂rect Q 0 0, valid Q z (radius Q z) := by
  have := Q.core_finite 0
  have he := MeasurePreserving.symm MeasurableEquiv.finTwoArrow
    (measurePreserving_finTwoArrow (volume.restrict (Q.core 0)))
  filter_upwards [he.quasiMeasurePreserving.ae (Plasma.eventual_good Q 2)] with z hz
  obtain ⟨n,h1,h2⟩ := hz.exists
  exact Classical.epsilon_spec (p:=valid Q z) ⟨Plasma.eps Q n,Plasma.eps_pos Q n,h1 0
    (mem_univ _),h1 1 (mem_univ _),h2 0 1 (by decide)⟩

lemma stable (hg : GaussianBox w Q d μ X) (hd : 0 < d) (z : Plane × Plane)
    (hr : valid Q z r) (ha : 0 < a) (hb : 0 < b) (har : a ≤ r) (hbr : b ≤ r) :
    edge μ X d a b z = edge μ X d r r z := by
  obtain ⟨hr,hx,hy,hs⟩ := hr
  calc
    _ = edge μ X d r b z := edge_outer hg hd ha har hb hx (core_le hy hbr) (by linarith)
    _ = edge μ X d b r (z.2,z.1) := edge_swap hg hr hb hx (core_le hy hbr)
    _ = edge μ X d r r (z.2,z.1) := edge_outer hg hd hb hbr hr hy hx
      (by rw [sep_symm]; linarith)
    _ = _ := edge_swap hg hr hr hy hx

def scaled (Q : Square) (μ : Measure Ω) (X : Ω → Probe → ℝ) (d a b : ℝ) (g : Plane × Plane → ℂ) :=
  (Q.core a ×ˢ Q.core b).indicator (fun y => g y * edge μ X d a b y)

def reference (Q : Square) (μ : Measure Ω) (X : Ω → Probe → ℝ) (d : ℝ) (g : Plane × Plane → ℂ)
    (z : Plane × Plane) := g z * edge μ X d (radius Q z) (radius Q z) z

lemma scaled_ae (hg : GaussianBox w Q d μ X) (hd : 0 < d)
    (g : Plane × Plane → ℂ) {a b : ℕ → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ha0 : Tendsto a atTop (𝓝 0)) (hb0 : Tendsto b atTop (𝓝 0)) :
    ∀ᵐ z ∂rect Q 0 0, Tendsto (fun i => scaled Q μ X d (a i) (b i) g z)
      atTop (𝓝 (reference Q μ X d g z)) := by
  filter_upwards [valid_ae Q] with z hz
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ha0.eventually (gt_mem_nhds hz.1),hb0.eventually (gt_mem_nhds hz.1)]
    with i hi hj
  have hm : z ∈ Q.core (a i) ×ˢ Q.core (b i) :=
    ⟨core_le hz.2.1 hi.le,core_le hz.2.2.1 hj.le⟩
  rw [scaled,indicator_of_mem hm,reference,stable hg hd z hz (ha i) (hb i) hi.le hj.le]

lemma rect_restrict (Q : Square) (ha : 0 < a) (hb : 0 < b) :
    (rect Q 0 0).restrict (Q.core a ×ˢ Q.core b) = rect Q a b := by
  unfold rect
  rw [Measure.prod_restrict,Measure.prod_restrict,
    Measure.restrict_restrict_of_subset (prod_mono
      (fun _ h => core_le h ha.le) (fun _ h => core_le h hb.le))]

lemma scaled_int (hg : GaussianBox w Q d μ X) (ha : 0 < a) (hb : 0 < b)
    {g : Plane × Plane → ℂ} {L : ℝ} (hgm : Measurable g) (hL : ∀ y, ‖g y‖ ≤ L)
    (hp : 0 < p) :
    Measurable (scaled Q μ X d a b g) ∧ Integrable (scaled Q μ X d a b g) (rect Q 0 0) ∧
    Integrable (fun y => ‖scaled Q μ X d a b g y‖^p) (rect Q 0 0) ∧
    (∫ y, ‖scaled Q μ X d a b g y‖^p ∂rect Q 0 0) ≤ L^p * moment Q μ X d p a b := by
  have := rect_finite Q a b
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hm := hgm.mul (edge_meas hg ha hb)
  have hs := (core_meas Q a).prod (core_meas Q b)
  have hn (y) : ‖g y * edge μ X d a b y‖^p ≤ L^p * ‖edge μ X d a b y‖^p := by
    rw [norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hL _) hp.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hi : Integrable (fun y => ‖edge μ X d a b y‖^p) (rect Q a b) := by
    refine (integrable_const ((a^(-d)*b^(-d))^p)).mono'
      ((edge_meas hg ha hb).norm.pow_const _).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) (edge_bound hg ha hb _) hp.le
  have hj : Integrable (fun y => ‖g y * edge μ X d a b y‖^p) (rect Q a b) := by
    refine (hi.const_mul (L^p)).mono' (hm.norm.pow_const _).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact hn y
  have he : (fun y => ‖scaled Q μ X d a b g y‖^p) =
      (Q.core a ×ˢ Q.core b).indicator (fun y => ‖g y * edge μ X d a b y‖^p) := by
    funext y
    by_cases h : y ∈ Q.core a ×ˢ Q.core b <;> simp [scaled,h,Real.zero_rpow hp.ne']
  refine ⟨hm.indicator hs,?_,?_⟩
  · rw [scaled,integrable_indicator_iff hs,IntegrableOn,rect_restrict Q ha hb]
    refine (integrable_const (L * (a^(-d)*b^(-d)))).mono' hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by
      rw [norm_mul]
      exact mul_le_mul (hL _) (edge_bound hg ha hb _) (norm_nonneg _) hL0
  · rw [he,integrable_indicator_iff hs,IntegrableOn,rect_restrict Q ha hb,
      integral_indicator hs,rect_restrict Q ha hb]
    exact ⟨hj,(integral_mono hj (hi.const_mul _) hn).trans_eq (integral_const_mul _ _)⟩

end Debye.Radial
