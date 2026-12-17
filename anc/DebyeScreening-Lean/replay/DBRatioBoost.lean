import DBRatioBalance

/-! Changing the dummy mass is an exact fibre identity. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

lemma boost_patch (B : RealBox ι) (H : Finset ι) (R : RealBox ι)
    (F : (ι → ℝ) → ℝ) (y : ι → ℝ) :
    (boost B H R).patch (fun i => i ∈ Hᶜ) (fun x => F (wipe H x)) y = probe B Hᶜ F := by
  let P (i : ι) := i ∈ Hᶜ
  let z := (cut P y).2
  let c := Real.exp (-(∑ i∈H,(fieldCov R.law i i)⁻¹ * join P 0 z i ^ 2)/2)
  have hc : c ≠ 0 := Real.exp_ne_zero _
  have he (u : ↥(Hᶜ) → ℝ) :
      (boost B H R).slice P z u = c * (ground B H).slice P z u := by
    have hs : (∑ i∈H,(fieldCov R.law i i)⁻¹ * join P u z i ^ 2) =
        ∑ i∈H,(fieldCov R.law i i)⁻¹ * join P 0 z i ^ 2 := by
      exact sum_congr rfl fun i hi => by simp only [join_at,P,mem_compl,hi,not_true,↓reduceDIte]
    unfold RealBox.slice
    rw [weight_boost,hs]
  apply Eq.trans _ (patch_ground B H F y)
  rw [patch,patch,patchMean,patchMean]
  simp only [show ∀ u,(boost B H R).slice (fun i => i ∈ Hᶜ) ((cut (fun i => i ∈ Hᶜ) y).2) u =
      c * (ground B H).slice (fun i => i ∈ Hᶜ) ((cut (fun i => i ∈ Hᶜ) y).2) u from he,
    mul_assoc,integral_const_mul,mul_div_mul_left _ _ hc]

variable {R : RealBox ι}
lemma boost_expect (h : Admits B Hᶜ) (hr : R.Grounded) (F : (ι → ℝ) → ℝ)
    (hf : Integrable (fun x => F (wipe H x)) (boost B H R).law) :
    (∫ x,F (wipe H x) ∂(boost B H R).law) = probe B Hᶜ F := by
  have hg := boost_ok B H R h hr
  have := (boost B H R).prob hg
  rw [(boost B H R).patch_integral (fun i => i ∈ Hᶜ) hg hf]
  · simp only [boost_patch,integral_const,probReal_univ,one_smul]
  rw [show (boost B H R).patch (fun i => i ∈ Hᶜ) (fun x => F (wipe H x)) =
      (fun _ => probe B Hᶜ F) by funext x; exact boost_patch B H R F x]
  exact integrable_const _

lemma boost_free (h : Admits B Hᶜ) (hr : R.Grounded) {F : (ι → ℝ) → ℝ}
    (hh : ∀ x,F (wipe H x) = F x) (hg : Integrable F (ground B H).law)
    (hb : Integrable F (boost B H R).law) :
    (∫ x,F x ∂(boost B H R).law) = ∫ x,F x ∂(ground B H).law := by
  have hu : (fun x => F (wipe H x)) = F := funext hh
  have he := boost_expect h hr F (by rwa [hu])
  have hf := live_expect h F (by rwa [hu])
  exact hu ▸ (he.trans hf.symm)

theorem boost_control (h : Admits B Hᶜ) (ha : ∀ i,0 ≤ B.activity i)
    (hr : R.Grounded)
    (hl : ∀ i ∉ H,∀ j ∉ H,fieldCov (ground B H).law i j ≤ fieldCov R.law i j)
    (i j : ι) : fieldCov (boost B H R).law i j ≤ fieldCov R.law i j := by
  have := R.prob hr
  have hp := (R.assoc hr).fieldCov_nonneg (R.coord_L2 hr) i j
  by_cases hi : i ∈ H
  · by_cases hij : i=j
    · subst j;exact boost_site h ha hr hi
    rw [boost_off B R hi hij]
    exact hp
  by_cases hj : j ∈ H
  · have he : fieldCov (boost B H R).law i j = fieldCov (boost B H R).law j i := by
      rw [fieldCov_eq,fieldCov_eq]
      simp only [mul_comm]
    rw [he,boost_off B R hj (show j ≠ i from fun he => hi (he ▸ hj))]
    exact hp
  apply Eq.trans_le _ (hl i hi j hj)
  rw [fieldCov_eq,fieldCov_eq]
  exact boost_free h hr (fun x => by simp [wipe,hi,hj])
    (((ground B H).coord_L2 (ground_grounded _ _ h) i).integrable_mul
      ((ground B H).coord_L2 (ground_grounded _ _ h) j))
    (((boost B H R).coord_L2 (boost_ok _ _ _ h hr) i).integrable_mul
      ((boost B H R).coord_L2 (boost_ok _ _ _ h hr) j))

lemma charge_wipe (B : RealBox ι) (H I X : Finset ι) (D : ℝ) (x : ι → ℝ) :
    charge B H I X D (wipe H x) = charge B H I X D x := by
  let J := H \ I
  have hd : Split (ground B H) J I := by
    refine ⟨sdiff_disjoint,?_,?_⟩
    · intro e he hi
      exact ((mem_filter.mp he).2.1 (mem_sdiff.mp hi).1).elim
    intro e he hi
    exact ((mem_filter.mp he).2.2 (mem_sdiff.mp hi).1).elim
  let u : J → ℝ := fun i => -x i
  have hw : wipe I (wipe H x) = wipe I (x + put J u) := by
    ext i
    by_cases hi : i ∈ I
    · simp [wipe,hi]
    by_cases hj : i ∈ H
    · simp [wipe,hi,hj,put_mem u (show i ∈ J from mem_sdiff.mpr ⟨hj,hi⟩),u]
    simp [wipe,hi,hj,put_not u (show i ∉ J from fun hh => hj (mem_sdiff.mp hh).1)]
  have he := hd.invariant (X\H) u x
  unfold charge
  apply congrArg (· / D)
  rw [← he]
  simp only [offer,hw]

end Debye.Pins
