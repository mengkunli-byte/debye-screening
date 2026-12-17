import DBRatioLive
import DBGibbsGreen

/-! Signed (non-coordinatewise) suppression of the real field by hard
zero pins. Arbitrary sources may be used; dummy coordinates are ignored. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

omit [Fintype ι] in
lemma wipe_zero {u : ι → ℝ} (hu : ∀ i∈H, u i = 0) : wipe H u = u := by
  ext i
  by_cases hi : i∈H
  · simp [wipe,hi,hu i hi]
  simp [wipe,hi]

lemma wipe_sum (H : Finset ι) (u x : ι → ℝ) :
    fieldSum u (wipe H x) = fieldSum (wipe H u) x := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ H <;> simp [wipe,hi]

lemma probe_ground (h : Admits B Hᶜ) (u : ι → ℝ) :
    (∫ x,fieldSum (wipe H u) x ^ 2 ∂(ground B H).law) =
       probe B Hᶜ (fun x => fieldSum u x ^ 2) := by
  have hg := ground_grounded B H h
  have hm := fieldSum_mem (wipe H u) ((ground B H).coord_L2 hg)
  have he := live_expect h (fun x => fieldSum u x ^ 2) (by
    simp only [wipe_sum,sq]
    exact hm.integrable_mul hm)
  simpa only [wipe_sum] using he

theorem ground_order (h : Admits B Kᶜ) (ha : ∀ i,0 ≤ B.activity i)
    (hk : K ⊆ H) (u : ι → ℝ) :
    (∫ x,fieldSum (wipe H u) x ^ 2 ∂(ground B H).law) ≤
      ∫ x,fieldSum (wipe K u) x ^ 2 ∂(ground B K).law := by
  have h' : Hᶜ ⊆ Kᶜ := fun _ hu => mem_compl.mpr (fun he => mem_compl.mp hu (hk he))
  rw [probe_ground (h.mono h') u,probe_ground h u]
  simpa only [source_apply,fieldSum] using h.signed ha h' (source u)

theorem ground_unpinned (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (H : Finset ι) (u : ι → ℝ) :
    (∫ x,fieldSum (wipe H u) x ^ 2 ∂(ground B H).law) ≤
      ∫ x,fieldSum u x ^ 2 ∂B.law := by
  rw [probe_ground (admits_all h _) u,← probe_all]
  simpa only [source_apply,fieldSum] using (admits_all h univ).signed ha
    (subset_univ Hᶜ) (source u)

theorem ground_site_free (h : B.Grounded) (H : Finset ι)
    {i j : ι} (hi : i ∉ H) (hj : j ∉ H) :
    fieldCov (ground B H).law i j ≤ fieldCov B.law i j := by
  rw [live_site (admits_all h _) hi hj,←fieldCov_probe B Hᶜ
    ⟨i,mem_compl.mpr hi⟩ ⟨j,mem_compl.mpr hj⟩]
  exact B.pinned_down _ h _ _

end Debye.Pins
