import DBRatioPythagoras
/-! Hitting probabilities in the presence of slits are subharmonic
even at the sites of the old slits (which are zero there). -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox Grid Grid.Poisson

variable {n : ℕ} {d A t : ℝ} {b : Wall} {H I : Finset (Site n)}


lemma polar_lap_inside (v : Heights n) (i : Site n) (he : groundedEnds i=0) :
    (box n d A t b).polar v (Pi.single i 1) =
      stiffness d * (4*v i - four (zeroExt v) (node i)) + t*v i := by
  have he' := polar_lap d A v (Pi.single i 1)
  simp only [polar,box,Pi.single_apply,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,↓reduceIte,he,lap,zeroExt_node,Nat.cast_zero,
    ite_self,zero_add,zero_mul,add_zero] at he' ⊢
  linarith

lemma ext_needle {ι : Type} [DecidableEq ι] [Fintype ι]
    {B : RealBox ι} {H I : Finset ι} (h : Admits (ground B H) I) (u : ι → ℝ)
    (i : ι) (hi : i ∈ I) :
    (if i ∈ H then 2*extension (ground B H) I u i
     else B.polar (wipe H (extension (ground B H) I u)) (Pi.single i 1)) = 0 := by
  have he := ext_test h u (Pi.single i 1) (fun j hj => by
    have hji : j ≠ i := fun he => hj (he.symm ▸ hi)
    simp [hji])
  rw [polar_ground] at he
  by_cases hH : i ∈ H
  · have hw : wipe H (Pi.single i (1:ℝ)) = 0 := by
      ext j
      by_cases hj : j = i
      · simp [hj,wipe,hH]
      simp [wipe,hj]
    rw [ite_eq_left hH]
    rw [hw,←B.action_apply,map_zero,zero_add] at he
    simpa [Pi.single_apply,mul_ite,hH] using he
  have hw := wipe_zero (u:=Pi.single i (1:ℝ)) (H:=H)
    (fun j hj => by
      have hji : j ≠ i := fun he => hH (he ▸ hj)
      simp [hji])
  rw [ite_eq_right hH]
  rw [hw] at he
  simpa [Pi.single_apply,mul_ite,hH] using he

lemma zeroExt_mono {v w : Heights n} (h : v ≤ w) (z : Point) :
    zeroExt v z ≤ zeroExt w z := by
  unfold zeroExt
  apply sum_le_sum
  intro i _
  split
  · exact h _
  exact le_rfl

lemma zeroExt_pos {v : Heights n} (h : 0 ≤ v) (z : Point) : 0 ≤ zeroExt v z := by
  simpa [zeroExt] using zeroExt_mono h z

lemma ext_sub (h : Admits (ground (box n d A t b) H) I) (ht : 0 ≤ t) (u : Heights n)
    (hu : 0 ≤ u) (i : Site n) (hi : i ∈ I) (he : groundedEnds i=0) :
    4*extension (ground (box n d A t b) H) I u i ≤
      four (zeroExt (extension (ground (box n d A t b) H) I u)) (node i) := by
  let f := extension (ground (box n d A t b) H) I u
  have hf : 0 ≤ f := ext_nonneg h u hu
  have hx := ext_needle h u i hi
  by_cases hH : i ∈ H
  · rw [ite_eq_left hH] at hx
    have hz : f i = 0 := (mul_eq_zero.mp hx).resolve_left (by norm_num)
    change 4*f i ≤ four (zeroExt f) (node i)
    rw [hz,mul_zero]
    exact add_nonneg (add_nonneg (add_nonneg (zeroExt_pos hf _) (zeroExt_pos hf _))
      (zeroExt_pos hf _)) (zeroExt_pos hf _)
  rw [ite_eq_right hH,polar_lap_inside _ _ he,show wipe H f i = f i from ite_eq_right hH] at hx
  have hk : 0 < stiffness d := h.1
  have hl : 4*f i ≤ four (zeroExt (wipe H f)) (node i) := by
    apply le_of_mul_le_mul_left _ hk
    nlinarith only [hx,mul_nonneg ht (hf i)]
  have hw : wipe H f ≤ f := by
    intro j
    by_cases hj : j ∈ H
    · simpa [wipe,hj] using hf j
    simp [wipe,hj]
  exact hl.trans (add_le_add (add_le_add (add_le_add (zeroExt_mono hw _)
    (zeroExt_mono hw _)) (zeroExt_mono hw _)) (zeroExt_mono hw _))

end Debye.Pins
