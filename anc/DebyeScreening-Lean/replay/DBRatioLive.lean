import DBRatioRiskPure

/-! Identifying all live-coordinate expectations, not just probabilities,
after hard pinning. The patch outside is exactly the dummy Gaussian. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

private lemma integral_fintype {α : Type} {i j : Fintype α} (f : (α → ℝ) → ℝ) :
    (letI := i; ∫ u,f u) = (letI := j; ∫ u,f u) := by rw [Subsingleton.elim i j]

lemma wipe_join (H : Finset ι) (u : ↥(Hᶜ) → ℝ) (z : Exterior (fun i => i ∈ Hᶜ)) :
    wipe H (join (fun i => i ∈ Hᶜ) u z) = put Hᶜ u := by
  ext i
  by_cases hi : i ∈ H
  · simp [wipe,hi,put_not u (show i ∉ Hᶜ by simp [hi])]
  rw [put_mem u (mem_compl.mpr hi)]
  simp [wipe,hi,join_at]

lemma patch_ground (B : RealBox ι) (H : Finset ι) (F : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    (ground B H).patch (fun i => i ∈ Hᶜ) (fun x => F (wipe H x)) y = probe B Hᶜ F := by
  let P (i : ι) := i ∈ Hᶜ
  let z := (cut P y).2
  let c := Real.exp (-(∑ i∈H,B.activity i) - ∑ i ∈ H,join P 0 z i ^ 2)
  have hc : c ≠ 0 := Real.exp_ne_zero _
  have he (u : ↥(Hᶜ) → ℝ) : (ground B H).slice P z u = c * B.weight (put Hᶜ u) := by
    have hs : (∑ i ∈ H,join P u z i ^ 2) = ∑ i ∈ H,join P 0 z i ^ 2 := by
      exact sum_congr rfl fun i hi => by simp only [join_at,P,mem_compl,hi,not_true,↓reduceDIte]
    unfold RealBox.slice
    rw [weight_ground,hs,wipe_join]
  rw [patch,patchMean]
  simp only [show ∀ u,(ground B H).slice (fun i => i ∈ Hᶜ) ((cut (fun i => i ∈ Hᶜ) y).2) u = c * B.weight (put Hᶜ u) from he,wipe_join,mul_assoc,integral_const_mul]
  rw [mul_div_mul_left _ _ hc]
  simp only [probe,fibre,zero_add]
  exact congrArg₂ (· / ·) (integral_fintype _) (integral_fintype _)

lemma live_expect (h : Admits B Hᶜ) (F : (ι → ℝ) → ℝ)
    (hf : Integrable (fun x => F (wipe H x)) (ground B H).law) :
    (∫ x,F (wipe H x) ∂(ground B H).law) = probe B Hᶜ F := by
  have hg := ground_grounded B H h
  have := (ground B H).prob hg
  rw [(ground B H).patch_integral (fun i => i ∈ Hᶜ) hg hf]
  · simp only [patch_ground,integral_const,probReal_univ,one_smul]
  rw [show (ground B H).patch (fun i => i ∈ Hᶜ) (fun x => F (wipe H x)) =
      (fun _ => probe B Hᶜ F) by funext x; exact patch_ground B H F x]
  exact integrable_const _

lemma live_site (h : Admits B Hᶜ) {i j : ι} (hi : i ∉ H) (hj : j ∉ H) :
    fieldCov (ground B H).law i j = probe B Hᶜ (fun x => x i * x j) := by
  have hg := ground_grounded B H h
  have hm := (ground B H).coord_L2 hg
  rw [RealBox.fieldCov_eq]
  have he := live_expect h (fun x => x i * x j) (by
    simp only [wipe,hi,hj,↓reduceIte];exact (hm i).integrable_mul (hm j))
  simpa only [wipe,hi,hj,↓reduceIte] using he

lemma fibre_probe_free {F : (ι → ℝ) → ℝ} (h : I ⊆ Hᶜ) :
    probe (ground B H) I F = probe B I F := by
  rw [probe,probe,fibre_ground B h]
  simp only [ground_live B h,mul_assoc,integral_const_mul]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

lemma fieldCov_probe (B : RealBox ι) (I : Finset ι) (i j : I) :
    fieldCov (B.pinned (fun i => i ∈ I)) i j =
      probe B I (fun x => x i * x j) := by
  have hu (u : I → ℝ) : B.slice (fun i => i ∈ I) 0 u = B.weight (put I u) := by
    unfold RealBox.slice
    congr 1; ext k
    by_cases hk : k ∈ I
    · rw [put_mem u hk];simp [join_at,hk]
    rw [put_not u hk];simp [join_at,hk]
  simp only [fieldCov,covar,B.pinned_center,mul_zero,sub_zero]
  rw [B.pinned_eval]
  simp only [hu,probe,fibre,zero_add,put_mem _ i.property,put_mem _ j.property]
  exact congrArg₂ (· / ·) (integral_fintype _) (integral_fintype _)

theorem ground_site_le (h : Admits B Kᶜ) (hk : K ⊆ H)
    {i j : ι} (hi : i ∉ H) (hj : j ∉ H) :
    fieldCov (ground B H).law i j ≤ fieldCov (ground B K).law i j := by
  have h' : Hᶜ ⊆ Kᶜ := fun _ hu => mem_compl.mpr (fun he => mem_compl.mp hu (hk he))
  have hh := (ground B K).pinned_down (fun i => i ∈ Hᶜ) (ground_grounded B K h)
    ⟨i,mem_compl.mpr hi⟩ ⟨j,mem_compl.mpr hj⟩
  rw [fieldCov_probe,fibre_probe_free h'] at hh
  rwa [live_site (h.mono h') hi hj]

end Debye.Pins
