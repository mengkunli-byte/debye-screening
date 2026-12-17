import DBRatioPatch

/-! Two disjoint conditional Gibbs projections may be made successively.
This is an identity of the actual normalized finite box measure. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {f g : (ι → ℝ) → ℝ}

lemma CoordLip.outside {I : ι → Prop} (hf : CoordLip a f)
    (h : ∀ i, I i → a i = 0) : RealBox.outside I f := by
  intro u z
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply (hf.full _ _).trans
  apply Finset.sum_nonpos
  intro i _
  by_cases hi : I i
  · simp [h i hi]
  · simp [RealBox.join_at,hi]

namespace RealBox
variable (B : RealBox ι) (I J : ι → Prop)
lemma patch_integral (h : B.Grounded) (h1 : Integrable f B.law)
    (h2 : Integrable (B.patch I f) B.law) :
    (∫ x, f x ∂B.law) = ∫ x, B.patch I f x ∂B.law := by
  simpa using B.patch_rule I (f:=f) (g:=1) h (by simpa using h1)
    (by simpa using h2) (fun _ _ => rfl)

theorem patch_cov (h : B.Grounded)
    (If : MemLp f 2 B.law) (Ig : MemLp g 2 B.law)
    (ho : outside I g) (hp : outside J (B.patch I f))
    (hf : CoordLip a (B.patch I f)) (hg : CoordLip b (B.patch J g)) :
    covar B.law f g = covar B.law (B.patch I f) (B.patch J g) := by
  have := B.prob h
  have IX := hf.mem (B.coord_L2 h)
  have IY := hg.mem (B.coord_L2 h)
  calc
    _ = covar B.law (B.patch I f) g := by
      rw [covar,covar, B.patch_rule I h (If.integrable_mul Ig) (IX.integrable_mul Ig) ho,
        B.patch_integral I h (If.integrable (by norm_num)) (IX.integrable (by norm_num))]
    _ = _ := by
      rw [covar_comm, covar_comm _ (B.patch I f), covar, covar,
        B.patch_rule J h (Ig.integrable_mul IX) (IY.integrable_mul IX) hp,
        B.patch_integral J h (Ig.integrable (by norm_num)) (IY.integrable (by norm_num))]

theorem patch_bound (h : B.Grounded)
    (If : MemLp f 2 B.law) (Ig : MemLp g 2 B.law)
    (ho : outside I g) (hp : ∀ i, J i → a i = 0)
    (hf : CoordLip a (B.patch I f)) (hg : CoordLip b (B.patch J g)) :
    |covar B.law f g| ≤ ∑ i, ∑ j, a i * b j * fieldCov B.law i j := by
  rw [B.patch_cov I J h If Ig ho (hf.outside hp) hf hg]
  exact B.newman h hf hg

end RealBox
end Debye
