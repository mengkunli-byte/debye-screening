import DBRatioSignOrder

/-! Orthogonal extension from the complement of an arbitrary patch. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

def dual (B : RealBox ι) (I : Finset ι) : (ι → ℝ) →ₗ[ℝ] Module.Dual ℝ (I → ℝ) :=
  (put I).dualMap.comp B.action

def correction (B : RealBox ι) (I : Finset ι) (x : ι → ℝ) :=
  Function.invFun ((dual B I).comp (put I)) (dual B I x)

def extension (B : RealBox ι) (I : Finset ι) (x : ι → ℝ) :=
  x - put I (correction B I x)

lemma ext_out (B : RealBox ι) (I : Finset ι) (x : ι → ℝ) (i : ι) (hi : i ∉ I) :
    extension B I x i = x i := by simp [extension,put_not _ hi]

lemma Admits.dual_pos (h : Admits B I) (u : I → ℝ) (hu : u ≠ 0) :
    0 < B.q (put I u) := by
  obtain ⟨a,ha,hd⟩ := h.lower
  exact (mul_pos ha (sqnorm_pos hu)).trans_le (hd _)

lemma Admits.dual_bij (h : Admits B I) : Function.Bijective ((dual B I).comp (put I)) := by
  have hi : Function.Injective ((dual B I).comp (put I)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    by_contra he
    apply (h.dual_pos u he).ne'
    rw [←polar_diag]
    change ((dual B I).comp (put I)) u u = _
    rw [hu];rfl
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi⟩

lemma ext_linear (h : Admits B I) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), ∀ x,L x = extension B I x := by
  let R := LinearEquiv.ofBijective _ h.dual_bij
  refine ⟨LinearMap.id - (put I).comp (R.symm.toLinearMap.comp (dual B I)),fun x => ?_⟩
  have he : R.symm (dual B I x) = correction B I x := by
    apply h.dual_bij.injective
    exact (R.apply_symm_apply _).trans
      (Function.rightInverse_invFun h.dual_bij.surjective (dual B I x)).symm
  simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,he,extension]

lemma ext_orth (h : Admits B I) (x : ι → ℝ) (u : I → ℝ) :
    B.polar (extension B I x) (put I u) = 0 := by
  have he : dual B I (put I (correction B I x)) = dual B I x :=
    Function.rightInverse_invFun h.dual_bij.surjective _
  change dual B I (extension B I x) u = 0
  rw [extension,map_sub,he,sub_self];rfl

omit [Fintype ι] in
lemma as_put {x : ι → ℝ} (hx : ∀ i ∉ I,x i = 0) : ∃ u : I → ℝ, put I u = x := by
  refine ⟨fun i => x i,?_⟩
  ext i
  by_cases hi : i∈I
  · rw [put_mem _ hi]
  rw [put_not _ hi,hx i hi]

lemma ext_test (h : Admits B I) (x u : ι → ℝ) (hu : ∀ i ∉ I,u i = 0) :
    B.polar (extension B I x) u = 0 := by
  obtain ⟨v,rfl⟩ := as_put hu
  exact ext_orth h x _

lemma Admits.comparison (h : Admits B I) (x : ι → ℝ)
    (ho : ∀ i ∉ I,0 ≤ x i)
    (hp : ∀ u : ι → ℝ, (∀ i ∉ I, u i = 0) → u ≤ 0 → B.polar x u ≤ 0) :
    0 ≤ x := by
  let v : ι → ℝ := fun i => min (x i) 0
  have hv (i) (hi : i ∉ I) : v i = 0 := min_eq_right (ho _ hi)
  have ht : B.q v ≤ B.polar x v := by
    unfold q polar
    apply add_le_add
    · apply sum_le_sum
      intro i _
      unfold v
      rcases le_total (x i) 0 with hi|hi
      · rw [min_eq_left hi,sq,mul_assoc]
      simp [min_eq_right hi]
    apply sum_le_sum
    intro e _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ h.1.le
    change (min (x e.1) 0-min (x e.2) 0)^2 ≤ _ * (min (x e.1) 0-min (x e.2) 0)
    rcases le_total (x e.1) 0 with hi|hi <;> rcases le_total (x e.2) 0 with hj|hj <;>
      first | rw [min_eq_left hi,min_eq_left hj,sq]
            | rw [min_eq_right hi,min_eq_right hj];simp
            | rw [min_eq_left hi,min_eq_right hj];nlinarith only [mul_nonpos_of_nonpos_of_nonneg hi hj]
            | rw [min_eq_right hi,min_eq_left hj];nlinarith only [mul_nonpos_of_nonneg_of_nonpos hi hj]
  have hz := ht.trans (hp v hv (fun i => min_le_right _ _))
  obtain ⟨u,he⟩ := as_put hv
  have hu : u = 0 := by
    by_contra hm
    exact (h.dual_pos u hm).not_ge (he.symm ▸ hz)
  rw [hu,map_zero] at he
  exact fun i => (congrFun he i).trans_le (min_le_left _ _)

lemma ext_nonneg (h : Admits B I) (x : ι → ℝ) (hx : 0 ≤ x) : 0 ≤ extension B I x :=
  h.comparison _ (fun i hi => by rw [ext_out _ _ _ _ hi];exact hx _)
    fun u hu _ => (ext_test h x u hu).le

end Debye.Pins
