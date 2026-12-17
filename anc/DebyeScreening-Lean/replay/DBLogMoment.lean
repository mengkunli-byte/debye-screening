import DBLogUniform

/-! Removal of both radial cutoffs in an arbitrary weighted second moment.
Neither a per-wall Green asymptotic nor a rate at the boundary is required. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Radial
open Grid Contour Onsager

variable {a b d : ℝ} {Q : Square} {w : Wall}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}

def bilinear (Q : Square) (μ : Measure Ω) (X : Ω → Probe → ℝ) (d a b : ℝ)
    (g : Plane × Plane → ℂ) := ∫ z, g z * edge μ X d a b z ∂rect Q a b

lemma bilinear_tends (hg : GaussianBox w Q d μ X) (hd : 0 < d) (hd1 : d < 1)
    {g : Plane × Plane → ℂ} {L : ℝ} (hgm : Measurable g) (hL : ∀ y, ‖g y‖ ≤ L)
    {f j : ℕ → ℝ} (hf : ∀ i, 0 < f i ∧ f i ≤ Q.radius)
    (hj : ∀ i, 0 < j i ∧ j i ≤ Q.radius)
    (hf0 : Tendsto f atTop (𝓝 0)) (hj0 : Tendsto j atTop (𝓝 0)) :
    Tendsto (fun i => bilinear Q μ X d (f i) (j i) g) atTop
      (𝓝 (∫ z, reference Q μ X d g z ∂rect Q 0 0)) := by
  have := rect_finite Q 0 0
  obtain ⟨q,hq,hq1⟩ := exists_between hd1
  let p := q/d
  have hp : 1 < p := (one_lt_div hd).mpr hq
  have hp0 := zero_lt_one.trans hp
  have hq' : d*p < 1 := (mul_div_cancel₀ _ hd.ne').trans_lt hq1
  let B := L^p * coeff (uvCost d (d*p) p Q) (d/(d*p)*p) 2
  have hi (n : ℕ) := scaled_int hg (hf n).1 (hj n).1 hgm hL hp0
  have hb (n) : (∫ z, ‖scaled Q μ X d (f n) (j n) g z‖^p ∂rect Q 0 0) ≤ B :=
    (hi n).2.2.2.trans (mul_le_mul_of_nonneg_left
      (mixed_Lp hg (hf n).1 (hj n).1 (hf n).2 (hj n).2 hd hp0 hq')
        (Real.rpow_nonneg ((norm_nonneg _).trans (hL 0)) _))
  have hm := scaled_ae hg hd g (fun n => (hf n).1) (fun n => (hj n).1) hf0 hj0
  have ht := Plasma.vitali hp (fun n => (hi n).1)
    (fun n => (hi n).2.1) (fun n => (hi n).2.2.1) hb hm
  apply ht.2.congr
  intro n
  rw [scaled,integral_indicator ((core_meas _ _).prod (core_meas _ _)),
    rect_restrict Q (hf n).1 (hj n).1]
  rfl

lemma trim (Q : Square) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝[>] 0)) :
    ∃ j : ℕ → ℝ, j =ᶠ[atTop] f ∧ (∀ n, 0 < j n ∧ j n ≤ Q.radius) ∧
      Tendsto j atTop (𝓝 0) := by
  obtain ⟨ht,hpos⟩ := tendsto_nhdsWithin_iff.mp hf
  let j := fun n => if 0 < f n ∧ f n ≤ Q.radius then f n else Q.radius
  have he : j =ᶠ[atTop] f := by
    filter_upwards [hpos,ht.eventually (gt_mem_nhds Q.pos)] with i hi hi'
    exact ite_eq_left ⟨hi,hi'.le⟩
  refine ⟨j,he,fun n => ?_,ht.congr' he.symm⟩
  unfold j
  split
  · assumption
  · exact ⟨Q.pos,le_rfl⟩

lemma bilinear_limit (hg : GaussianBox w Q d μ X) (hd : 0 < d) (hd1 : d < 1)
    {g : Plane × Plane → ℂ} {L : ℝ} (hgm : Measurable g) (hL : ∀ y, ‖g y‖ ≤ L) :
    Tendsto (fun z : ℝ × ℝ => bilinear Q μ X d z.1 z.2 g)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (∫ z, reference Q μ X d g z ∂rect Q 0 0)) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro f hf
  obtain ⟨a,ha,h1,h2⟩ := trim Q (tendsto_fst.comp hf)
  obtain ⟨b,hb,h3,h4⟩ := trim Q (tendsto_snd.comp hf)
  apply (bilinear_tends hg hd hd1 hgm hL h1 h3 h2 h4).congr'
  filter_upwards [ha,hb] with n hn hn'
  rw [hn,hn']
  rfl

def rwCut (Q : Square) (X : Ω → Probe → ℝ) (d : ℝ) (f : Weight) (a : ℝ) (ω : Ω) :=
  regularized Q d a f (X ω)

lemma weighted_pair (hg : GaussianBox w Q d μ X) (ha : 0 < a) (hb : 0 < b) (f : Weight) :
    Integrable (fun ω => rwCut Q X d f a ω * star (rwCut Q X d f b ω)) μ ∧
    (∫ ω, rwCut Q X d f a ω * star (rwCut Q X d f b ω) ∂μ) =
      bilinear Q μ X d a b (times f) := by
  obtain ⟨L,hL⟩ := f.bdd
  simpa only [output,rwCut,regularized,one_mul,bilinear,edge] using
    pair_fubini hg ha hb f.meas hL 1 (a^(-d)) (b^(-d))

theorem weighted_limit (hg : GaussianBox w Q d μ X) (hd : 0 < d) (hd1 : d < 1)
    (f : Weight) :
    ∃ z : ℂ, Tendsto (fun r : ℝ × ℝ =>
      ∫ ω, rwCut Q X d f r.1 ω * star (rwCut Q X d f r.2 ω) ∂μ)
        ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 z) := by
  obtain ⟨L,hL⟩ := f.bdd
  have hm : Measurable (times f) :=
    (f.meas.comp measurable_fst).mul (continuous_star.measurable.comp (f.meas.comp measurable_snd))
  have h : ∀ y, ‖times f y‖ ≤ L*L := by
    intro y
    rw [times,norm_mul,norm_star]
    exact mul_le_mul (hL _) (hL _) (norm_nonneg _) ((norm_nonneg _).trans (hL 0))
  refine ⟨_,(bilinear_limit hg hd hd1 hm h).congr' ?_⟩
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually self_mem_nhdsWithin] with r hr hr'
  exact (weighted_pair hg hr hr' f).2.symm

end Debye.Radial
#print axioms Debye.Radial.weighted_limit
