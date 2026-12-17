import DBRatioSub
/-! A slit-independent Poisson kernel estimate in a subpatch. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox Grid Grid.Poisson

variable {n : ℕ} {d A t : ℝ} {b : Wall} {H I : Finset (Site n)}


theorem ext_poisson {k : ℕ} (P : SquareBlock n k)
    (h : Admits (ground (box n d A t b) H) I) (ht : 0 ≤ t)
    (hi : I ⊆ P.points) (he : ∀ i∈I,groundedEnds i = 0)
    {p : Site n} (hp : p ∉ P.points)
    (i : Site n) (hi' : i ∈ P.points) :
    |extension (ground (box n d A t b) H) I (Pi.single p 1) i| *
      (1+Poisson.dist (node i) (node p)) ≤ 8 := by
  let f := extension (ground (box n d A t b) H) I (Pi.single p 1)
  have hu : 0 ≤ (Pi.single p 1 : Heights n) := by
    intro i; simp [Pi.single_apply];split <;> norm_num
  have hf : 0 ≤ f := ext_nonneg h _ hu
  have hs : ∀ z ∈ P.region, 4 * zeroExt f z ≤ four (zeroExt f) z := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    rw [zeroExt_node]
    by_cases hI : j ∈ I
    · exact ext_sub h ht _ hu j hI (he j hI)
    have hjp : j ≠ p := fun he => hp (he ▸ hj)
    rw [show f j = 0 by simp [f,ext_out _ _ _ _ hI,hjp],mul_zero]
    exact add_nonneg (add_nonneg (add_nonneg (zeroExt_pos hf _) (zeroExt_pos hf _))
      (zeroExt_pos hf _)) (zeroExt_pos hf _)
  obtain ⟨v,hv,hn,hp',he'⟩ := P.axis hp
  have hb : ∀ z ∈ P.region,∀ w,Poisson.dist w z ≤ 1 → w ∉ P.region →
      zeroExt f w ≤ v w := by
    intro z hz w hw hw'
    by_cases hc : ∃ i : Site n,w = node i
    · obtain ⟨a,rfl⟩ := hc
      have ha : a ∉ I := fun h => hw' (mem_image_of_mem _ (hi h))
      rw [zeroExt_node]
      by_cases hap : a = p
      · subst a
        simp [f,ext_out _ _ _ _ ha,hp']
      rw [show f a = 0 by simp [f,ext_out _ _ _ _ ha,hap]]
      exact hn z hz _ hw
    push Not at hc
    rw [zeroExt_out _ _ hc]
    exact hn z hz _ hw
  have hmem : node i ∈ P.region := mem_image_of_mem _ hi'
  have hv' := Poisson.compare hs hv hb _ hmem
  rw [zeroExt_node] at hv'
  rw [abs_of_nonneg (hf i)]
  exact (mul_le_mul_of_nonneg_right hv' (add_nonneg zero_le_one (dist_nn _ _))).trans
    (he' _ hmem)

end Debye.Pins
