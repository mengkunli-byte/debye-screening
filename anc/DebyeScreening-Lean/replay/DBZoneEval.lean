import DBLowScore

/-! On the complement of a soft crossing event the signed two-window
moment is small, by conditional sign cancellation. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Cross.Cordon
open Grid RealBox

variable {m N : ℕ} {b : Bool} {x : Cell} {d : Dir} {t : ℝ}
    {B : RealBox (Site m)} {S : Finset (Site m × Site m)}

lemma sum_patch {I : Site m → Prop} {U : Finset (Subtype I)}
    (hu : ∀ i ∈ U, i.val ∈ patch m b N x)
    (f : Site m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ U, f i.val) ≤ ∑ i ∈ patch m b N x, f i := by
  have hh : U.image Subtype.val ⊆ patch m b N x := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hu _ hj
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => hf i))
  exact (sum_image (f:=f) (s:=U) (g:=Subtype.val) Subtype.val_injective.injOn).ge

namespace Zone
variable (Z : Zone m b N x d)

def charge (u : InPatch Z.I) :=
  (∑ i ∈ Z.U, u i)*(∑ j ∈ Z.V, u j)

def gathered (S : Finset (Site m × Site m)) (u : InPatch Z.I) :=
  ∑ i ∈ Z.U, ∑ j ∈ Z.V, if contact i.val j.val S then u i*u j else 0

lemma score_ge (he : B.bonds ⊆ Grid.bonds m)
    (hs : S ⊆ B.bonds) {u : InPatch Z.I} (hp : B.bondProb S (join Z.I u 0) ≠ 0) :
    Z.gathered S u ≤ score b N x d (radialMark (join Z.I u 0,S)) := by
  let w (i j : Site m) := |join Z.I u 0 i| * |join Z.I u 0 j| *
    hit {T | spans b N x d T i j} S
  have hw (i j) : 0 ≤ w i j :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hit_pos _ _)
  have h₀ : score b N x d (radialMark (join Z.I u 0,S)) =
      ∑ i ∈ patch m b N x, ∑ j ∈ patch m b N x, w i j := by
    simp only [score,radialMark,Pi.abs_apply,max_eq_left (abs_nonneg (_:ℝ)),w]
  rw [h₀]
  apply le_trans _ (sum_patch (U:=Z.U) (fun i hi => (Z.first i hi).1)
    (fun i => ∑ j ∈ patch m b N x, w i j) (fun i => sum_nonneg fun j _ => hw i j))
  apply sum_le_sum
  intro i hi
  apply le_trans _ (sum_patch (U:=Z.V) (fun j hj => (Z.last j hj).1) (w i.val) (hw i.val))
  apply sum_le_sum
  intro j hj
  split
  · next hc =>
      have ha := Z.contributes he hs hp hi hj hc
      unfold w
      rw [hit_mem (show S ∈ {T | spans b N x d T i.val j.val} from ha),mul_one]
      simp only [join_at,i.property,j.property,↓reduceDIte]
      exact (le_abs_self _).trans (abs_mul _ _).le
  · exact hw _ _

variable {F : Mark (Site m) → ℝ}

lemma slice_ij (h : B.Grounded) (hs : S ∈ B.bonds.powerset) (hf : SoftTest F)
    (i j : Subtype Z.I) :
    Integrable (fun u => B.jointSlice Z.I S F u *
      (if contact i.val j.val S then u i*u j else 0)) ∧
    (∫ u, B.jointSlice Z.I S F u * (u i * u j)) =
    ∫ u, B.jointSlice Z.I S F u * (if contact i.val j.val S then u i*u j else 0) := by
  by_cases ha : contact i.val j.val S
  · simp only [ha,ite_true]
    exact ⟨B.jointSlice_int Z.I S F h hs hf i j,trivial⟩
  · simp only [ha,ite_false,mul_zero,B.jointSlice_zero Z.I S F h hs hf i j ha,integral_zero]
    exact ⟨integrable_zero _ _ _,trivial⟩

lemma slice_terms (h : B.Grounded) (hs : S ∈ B.bonds.powerset) (hf : SoftTest F) :
    Integrable (fun u => B.jointSlice Z.I S F u * Z.charge u) ∧
    Integrable (fun u => B.jointSlice Z.I S F u * Z.gathered S u) ∧
    (∫ u,B.jointSlice Z.I S F u * Z.charge u) =
    ∫ u,B.jointSlice Z.I S F u * Z.gathered S u := by
  have ht (u : InPatch Z.I) : Z.charge u = ∑ i ∈ Z.U, ∑ j ∈ Z.V, u i * u j := by
    rw [charge,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  have hi (i j : Subtype Z.I) := B.jointSlice_int Z.I S F h hs hf i j
  have hj (i j : Subtype Z.I) := (Z.slice_ij h hs hf i j).1
  simp_rw [ht,gathered,mul_sum]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j,
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hj i j,?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hj i j)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j),integral_finsetSum _ (fun j _ => hj i j)]
  exact sum_congr rfl fun j _ => (Z.slice_ij h hs hf i j).2

end Zone
end Debye.Cross.Cordon
