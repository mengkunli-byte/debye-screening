import DBRatioConnect

/-!
# The marked law of the actual real box

Construct the joint law rather than assuming an independent bond field.
Its field marginal is the original law. A conditional integral formula
works directly on the space of one oriented copy of each lattice edge.
-/

open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Debye.RealBox

abbrev Mark (ι : Type) := (ι → ℝ) × Finset (ι × ι)

variable {ι : Type} [Fintype ι] (B : RealBox ι)

def markedPart (s : Finset (ι × ι)) : Measure (Mark ι) :=
  (B.law.withDensity (fun x => ENNReal.ofReal (B.bondProb s x))).map (fun x => (x,s))

def marked : Measure (Mark ι) := ∑ s ∈ B.bonds.powerset, B.markedPart s

omit [Fintype ι] in
lemma join_meas (s : Finset (ι × ι)) : Measurable (fun x : ι → ℝ => (x,s)) :=
  measurable_id.prodMk measurable_const

lemma marked_fst (h : B.Grounded) : B.marked.map Prod.fst = B.law := by
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply measurable_fst ht,marked,Measure.finsetSum_apply]
  have hj (s : Finset (ι × ι)) : B.markedPart s (Prod.fst ⁻¹' t) =
      ∫⁻ x in t, ENNReal.ofReal (B.bondProb s x) ∂B.law := by
    rw [markedPart,Measure.map_apply (join_meas s) (ht.preimage measurable_fst)]
    exact withDensity_apply _ ht
  simp_rw [hj]
  rw [← lintegral_finsetSum B.bonds.powerset
    (fun s _ => (B.bondProb_cont s).measurable.ennreal_ofReal)]
  have hx (x : ι → ℝ) :
      (∑ s ∈ B.bonds.powerset, ENNReal.ofReal (B.bondProb s x)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => B.bondProb_pos s h x),
      B.bondProd x,ENNReal.ofReal_one]
  simp_rw [hx]
  exact setLIntegral_one _

lemma marked_prob (h : B.Grounded) : IsProbabilityMeasure B.marked := by
  have hp := B.prob h
  constructor
  have ht := congrArg (fun μ : Measure (ι → ℝ) => μ Set.univ) (B.marked_fst h)
  simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,
    Set.preimage_univ,measure_univ] using ht

lemma marked_integral (h : B.Grounded) {f : Mark ι → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ ω, |f ω| ≤ C) :
    (∫ ω, f ω ∂B.marked) =
      ∫ x, (∑ s ∈ B.bonds.powerset, B.bondProb s x * f (x,s)) ∂B.law := by
  have hp := B.prob h
  have hm := B.marked_prob h
  have hfi : Integrable f B.marked :=
    (integrable_const C).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hb ω)
  have hi (s : Finset (ι × ι)) (hs : s ∈ B.bonds.powerset) :
      Integrable (fun x => B.bondProb s x * f (x,s)) B.law := by
    apply (integrable_const C).mono'
      (((B.bondProb_cont s).measurable.mul (hf.comp (join_meas s))).aestronglyMeasurable)
    filter_upwards with x
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (B.bondProb_pos s h x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (B.bondProb_le s h hs x)).trans (hb _)
  unfold marked at *
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hfi),integral_finsetSum _ hi]
  refine sum_congr rfl fun s _ => ?_
  rw [markedPart,integral_map (join_meas s).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (B.bondProb_cont s).measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (B.bondProb_pos s h x),smul_eq_mul])

/-- Zero measure edges outside the legal graph can be excluded explicitly
when applying a deterministic criterion to an event of the marked law. -/
def reach (a b : ι → ℝ) : Set (Mark ι) :=
  {ω | ω.2 ⊆ B.bonds ∧ connected a b ω.2}

lemma reach_meas (a b : ι → ℝ) : MeasurableSet (B.reach a b) := by
  let E := {s : Finset (ι × ι) | s ⊆ B.bonds ∧ connected a b s}
  have hs : E.Countable := Set.to_countable _
  exact hs.measurableSet.preimage measurable_snd

lemma marked_connection (a b : ι → ℝ) (h : B.Grounded) :
    B.marked.real (B.reach a b) = B.probConnect a b := by
  rw [← integral_indicator_one (B.reach_meas a b)]
  have hb (ω : Mark ι) : |(B.reach a b).indicator (1 : Mark ι → ℝ) ω| ≤ 1 := by
    simp only [Set.indicator_apply, Pi.one_apply]; split <;> norm_num
  rw [B.marked_integral h (measurable_one.indicator (B.reach_meas a b)) hb,probConnect]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [cprob,sum_filter]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_powerset.mp hs
  simp [reach,Set.indicator_apply,hs',mul_ite]

end Debye.RealBox
