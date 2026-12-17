import DBSoftMark

/-! In the lower-dimensional hard-pinned integral, a cut-component flip
still kills signed two-site insertions against arbitrary bounded radial
weights depending on the entire chosen mark. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι) (I : ι → Prop)
    (S : Finset (ι × ι)) (F : Mark ι → ℝ)

def jointSlice (u : InPatch I) :=
  B.slice I 0 u * (B.bondProb S (join I u 0) * (1-F (radialMark (join I u 0,S))))

lemma jointSlice_int (h : B.Grounded) (hs : S ∈ B.bonds.powerset) (hf : SoftTest F)
    (i j : Subtype I) :
    Integrable (fun u => B.jointSlice I S F u * (u i * u j)) := by
  obtain ⟨M,hM,hb⟩ := B.pinned_dom I h i j 0
  have hu : Continuous (B.jointSlice I S F) :=
    (B.weight_cont.comp (join_cont I 0)).mul
      (((B.bondProb_cont S).comp (join_cont I 0)).mul ((continuous_const.sub (hf.cont S)).comp (join_cont I 0)))
  refine hM.mono' (hu.mul ((continuous_apply i).mul (continuous_apply j))).aestronglyMeasurable ?_
  filter_upwards with u
  have hv := hb u 0
  rw [sub_zero] at hv
  unfold jointSlice slice
  refine le_trans ?_ hv
  rw [Real.norm_eq_abs,mul_right_comm,abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_mul,abs_of_nonneg (B.bondProb_pos _ h _)]
  have hF (ω) : |1-F ω| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hf.bound ω).1,(hf.bound ω).2]
  exact (mul_le_of_le_one_right (B.bondProb_pos _ h _) (hF _)).trans (B.bondProb_le _ h hs _)

lemma flip_apply (J : ι → Prop) (x : ι → ℝ) {y : ι → ℝ}
    (hy : ∀ i, y i = if J i then -x i else x i)
    (hS : S ⊆ B.bonds) (hc : Stable S J) :
    B.weight y * B.bondProb S y = B.weight x * B.bondProb S x := by
  have hx : join J (fun i => x i) (fun i => x i) = x := by
    funext i; by_cases hi : J i <;> simp [join_at,hi]
  have he : join J (-(fun i => x i : InPatch J)) (fun i => x i) = y := by
    funext i; rw [hy]; by_cases hi : J i <;> simp [join_at,hi]
  simpa only [he,hx] using B.bond_invariant S J hS hc (fun i => x i) (fun i => x i)

lemma jointSlice_flip (J : ι → Prop) (hS : S ⊆ B.bonds) (hc : Stable S J)
    (u : InPatch (fun i : Subtype I => J i)) (z : Exterior (fun i : Subtype I => J i)) :
    B.jointSlice I S F (join (fun i : Subtype I => J i) (-u) z) =
    B.jointSlice I S F (join (fun i : Subtype I => J i) u z) := by
  let Y := fun i : Subtype I => J i
  let a := join I (join Y u z) 0
  let b := join I (join Y (-u) z) 0
  have hb (i : ι) : b i = if J i then -a i else a i := by
    by_cases hi : I i <;> by_cases hj : J i <;> simp [a,b,Y,join_at,hi,hj]
  have ha : radialMark (b,S) = radialMark (a,S) := by
    have ht : |b| = |a| := by
      funext i
      change |b i| = |a i|
      rw [hb]; split <;> simp
    simp only [radialMark,ht]
  change B.weight b * (B.bondProb S b * (1-F (radialMark (b,S)))) =
    B.weight a * (B.bondProb S a * (1-F (radialMark (a,S))))
  rw [ha,←mul_assoc,B.flip_apply S J a hb hS hc,mul_assoc]

lemma jointSlice_zero (h : B.Grounded) (hs : S ∈ B.bonds.powerset) (hf : SoftTest F)
    (i j : Subtype I) (hn : ¬contact i.val j.val S) :
    (∫ u,B.jointSlice I S F u * (u i * u j)) = 0 := by
  unfold contact at hn
  push Not at hn
  obtain ⟨J,hJ,hi,hj⟩ := hn
  let Y := fun i : Subtype I => J i
  let f := fun u => B.jointSlice I S F u * (u i * u j)
  have he (u : InPatch Y) (z : Exterior Y) : f (join Y (-u) z) = -f (join Y u z) := by
    unfold f Y
    rw [B.jointSlice_flip I S F J (mem_powerset.mp hs) hJ]
    simp only [join_at, hi, hj, ↓reduceDIte,Pi.neg_apply,neg_mul,mul_neg]
  have hz (z : Exterior Y) : (∫ u, f (join Y u z)) = 0 := by
    have he' := integral_neg_eq_self (fun u => f (join Y u z)) volume
    simp only [he,integral_neg] at he'
    linarith only [he']
  change (∫ u, f u) = 0
  rw [split_integral Y f (B.jointSlice_int I S F h hs hf i j)]
  simp only [hz,integral_zero]

end Debye.RealBox
