import DBNeumannRisk
import DBFreeCost

/-! A finite placement is a zero extension of the free-box law into
the ambient index space.  Only observables on its image may be tested. -/
open MeasureTheory Finset Filter
noncomputable section
namespace Debye.Cross

variable {m d : ℕ} {β z bK C T : ℝ} (f : Grid.Site m ↪ Grid.Site d)

def placed (v : Grid.Heights m) : Grid.Heights d := Function.extend f v 0

@[simp] lemma placed_at (v : Grid.Heights m) (i : Grid.Site m) :
    placed f v (f i) = v i := f.injective.extend_apply _ _ i

lemma placed_meas : Measurable (placed f) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := hi
    simp only [placed_at]
    exact measurable_pi_apply j
  · simp only [placed, Function.extend_apply' _ _ _ hi]
    exact measurable_const

lemma placed_mean (v : Grid.Heights m) :
    mean (univ.map f) (placed f v) = mean univ v := by
  simp only [mean,sum_map,placed_at,card_map]

lemma placed_lift (T : ℝ) (v : Grid.Heights m) (i : Grid.Site m) :
    principalLift (univ.map f) T (placed f v) (f i) = principalLift univ T v i := by
  simp only [principalLift,placed_at,placed_mean]

lemma placed_compass (μ : Measure (Grid.Heights m)) :
    (μ.map (placed f)).real (compass (Real.pi/4) (univ.map f)) =
      μ.real {v | Real.pi/8 < |principal (Real.pi/4) (Grid.averageH v)|} := by
  rw [Measure.real,Measure.map_apply (placed_meas f) compass_meas]
  simp only [compass, Set.preimage_ofPred_eq, mean,sum_map,placed_at,card_map,card_univ,Grid.averageH,
    show Real.pi/4/2 = Real.pi/8 by ring,Measure.real]

lemma placed_neutral {μ : Measure (Grid.Heights m)} (h : NeutralChi μ univ C) :
    NeutralChi (μ.map (placed f)) (univ.map f) C := by
  refine ⟨h.nonneg,?_⟩
  intro u hu hz
  let g := u ∘ f
  have hsum (a : Grid.Site d → ℝ) (ha : ∀ i, i ∉ univ.map f → a i = 0) :
      ∑ i, a (f i) = ∑ i, a i := by
    rw [←sum_map]
    exact sum_subset (subset_univ _) fun i _ hi => ha i hi
  obtain ⟨hi,hb⟩ := h.bound g (by simp) ((hsum u hu).trans hz)
  have he : (fun x => (∑ i, placed f x i*u i)^2) =
      (fun x : Grid.Heights m => (∑ i, x i*g i)^2) := by
    ext x
    rw [←hsum (fun i => placed f x i*u i) (fun i ho => by rw [hu _ ho,mul_zero])]
    simp only [placed_at,g,Function.comp_apply]
  have hμ := (show Continuous (fun x : Grid.Heights d => (∑ i, x i * u i)^2) by
    fun_prop).aestronglyMeasurable (μ:=μ.map (placed f))
  rw [integrable_map_measure hμ (placed_meas f).aemeasurable,
    integral_map (placed_meas f).aemeasurable hμ]
  simp only [Function.comp_def,he]
  rw [←hsum (fun i => (u i)^2) (fun i ho => by rw [hu _ ho]; norm_num)]
  exact ⟨hi,hb⟩

lemma of_free_chi (hd : 0 < β) (hC : 0 ≤ C) (h : Grid.NeutralChi β z bK C) :
    ∀ᶠ N in (atTop : Filter ℕ), ∀ m : ℕ, N ≤ m → ∀ p : Grid.Site m,
      NeutralChi (Grid.freeLaw p β (Grid.act β z bK (Grid.mesh N))) univ (C*(N:ℝ)^2) := by
  filter_upwards [h] with N hN m hm p
  refine ⟨by positivity,?_⟩
  intro u _ hu
  refine ⟨Grid.freeLaw_integrable _ hd _ _ hu,?_⟩
  simpa only [fieldSum,mul_comm] using hN m hm p u hu

end Debye.Cross
