import DBLogHatRead

/-! Unit-spacing comparison with the free logarithmic potential via three
concentric signed averages and tensor hats. -/
noncomputable section
open Finset MeasureTheory Topology Filter
namespace Debye.Grid
open Radial
variable {n : ℕ}

lemma step_separation (i j : Site n) (hij : i ≠ j) : 1 ≤ sep (coord i) (coord j) := by
  refine le_trans ?_ (sep_ge _ _)
  have h (a b : Fin n) (hne : a ≠ b) : 1 ≤ dist (a.val:ℝ) (b.val:ℝ) := by
    have h' : a.val ≠ b.val := fun hh => hne (Fin.ext hh)
    rw [Real.dist_eq,le_abs]
    rcases lt_or_gt_of_ne h' with ht|ht
    · right; linarith [show (a.val:ℝ)+1 ≤ b.val by exact_mod_cast ht]
    · left; linarith [show (b.val:ℝ)+1 ≤ a.val by exact_mod_cast ht]
  rw [Prod.dist_eq,le_max_iff]
  by_cases h₁ : i.1 = j.1
  · exact Or.inr (h _ _ (fun h₂ => hij (Prod.ext h₁ h₂)))
  · exact Or.inl (h _ _ h₁)

lemma smooth_bound (h : SmoothInterpolation) (f v : Heights n)
    (hf : ∀ i,0 < groundedEnds i → f i = 0) (hv : (∑ i,v i)=0) :
    4*Real.pi*(∑ i,v i*f i)- Shell.grad f ≤ 2*Real.pi*
      (-(∑ i,∑ j,v i*v j*Real.log (max 1 (sep (coord i) (coord j)))) +
        threeCost * ∑ i,(v i)^2) := by
  obtain ⟨u,L,C,hL,he,hc,ht⟩ := h f hf
  have hw (i : Site n) :
      Tendsto (fun m => tripleRead (coord i) (u m).1) atTop (𝓝 (f i)) := by
    have h₁ := mean_converges (coord i) (1/4) hc ht
    have h₂ := mean_converges (coord i) (1/8) hc ht
    have h₃ := mean_converges (coord i) (1/16) hc ht
    rw [←triple_interp i f]
    exact ((h₁.div_const 3).sub (h₂.const_mul 2)).add (h₃.const_mul (8/3))
  have hq := ((tendsto_finsetSum univ (fun i _ => (hw i).const_mul (v i))).const_mul
    (4*Real.pi)).sub (hL.mul_const (Shell.grad f))
  rw [one_mul] at hq
  exact le_of_tendsto_of_tendsto' hq tendsto_const_nhds (fun m =>
    le_trans (sub_le_sub_left (he m) _) (three_bound coord v step_separation hv (u m)))

private lemma quad_le {A E J : ℝ} (he : 0 ≤ E)
    (h : ∀ t : ℝ,2*t*A-t^2*E ≤ J) : A^2 ≤ E * J := by
  rcases he.eq_or_lt with he|he
  · have hh : A = 0 := by
      by_contra ha
      have h' := h ((J+1)/(2*A))
      have hj : 2*((J+1)/(2*A))*A = J+1 := by field_simp
      rw [←he,mul_zero,sub_zero,hj] at h'
      linarith
    simp [←he,hh]
  · have hz : 2*(A/E)*A-(A/E)^2*E = A^2/E := by field_simp; ring
    have h' := h (A/E)
    rw [hz,div_le_iff₀ he,mul_comm J] at h'
    exact h'

theorem log_compare_of (h : SmoothInterpolation) : LogComparison := by
  have hπ : 0 < 2*Real.pi := by positivity
  refine ⟨threeCost / (2*Real.pi),div_pos threeCost_pos hπ,?_⟩
  intro n f v hf hv
  have hp : 0 ≤ Shell.grad f := sum_nonneg fun e _ => sq_nonneg _
  refine quad_le hp ?_
  intro t
  let s := 2*Real.pi*t
  have hb := smooth_bound h (fun i => s*f i) v (fun i hi => by rw [hf i hi,mul_zero]) hv
  have he : Shell.grad (fun i => s*f i) = s^2 * Shell.grad f := by
    simp only [Shell.grad,Shell.diffCost,mul_sum,←mul_sub,mul_pow]
  have hu : (∑ i,v i*(s*f i)) = s*(∑ i,v i*f i) := by
    simp only [mul_sum,mul_left_comm]
  rw [he,hu] at hb
  apply (mul_le_mul_iff_right₀ (pow_pos hπ 2)).mp
  unfold s at hb
  convert hb using 1 <;> field_simp <;> ring

end Debye.Grid
#print axioms Debye.Grid.log_compare_of
