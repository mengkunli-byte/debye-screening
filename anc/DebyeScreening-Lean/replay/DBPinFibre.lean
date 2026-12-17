import DBRatioDensity
import DBRatioBonds
import DBRatioPatch

/-!
# Real site fibres, including a free box after its first zero pin

I denotes the sites still integrated. No box-size uniform lower bound
on the smallest quadratic eigenvalue is used in this file.
-/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox

variable {ι : Type} [DecidableEq ι] {I J : Finset ι}

def put (I : Finset ι) : (I → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun u i := if h : i ∈ I then u ⟨i,h⟩ else 0
  map_add' u v := by ext i; simp; split <;> simp
  map_smul' a u := by ext i; simp

lemma put_mem (u : I → ℝ) {i} (hi : i ∈ I) : put I u i = u ⟨i,hi⟩ :=
  dite_eq_left hi

lemma put_not (u : I → ℝ) {i} (hi : i ∉ I) : put I u i = 0 :=
  dite_eq_right hi

lemma put_inj (I : Finset ι) : Function.Injective (put I) := by
  intro x y he
  ext i
  exact (put_mem x i.property).symm.trans ((congrFun he i).trans (put_mem y i.property))

lemma put_union (h : Disjoint I J) (u : I → ℝ) (v : J → ℝ) :
    put (I ∪ J) (MeasurableEquiv.piFinsetUnion (fun _ => ℝ) h (u,v)) =
      put I u + put J v := by
  ext i
  rw [Pi.add_apply]
  by_cases hi : i ∈ I
  · have hj : i ∉ J := disjoint_left.mp h hi
    rw [put_mem u hi,put_not v hj,add_zero,put_mem _ (mem_union_left J hi)]
    exact Equiv.piFinsetUnion_left (fun _ => ℝ) h hi _
  by_cases hj : i ∈ J
  · rw [put_not u hi,put_mem v hj,zero_add,put_mem _ (mem_union_right I hj)]
    exact Equiv.piFinsetUnion_right (fun _ => ℝ) h hj _
  rw [put_not u hi,put_not v hj,zero_add,put_not _ (by simp [hi,hj])]

variable [Fintype ι] {B : RealBox ι}

lemma put_sq (u : I → ℝ) : sqnorm (put I u) = sqnorm u := by
  unfold sqnorm
  rw [←sum_subset (subset_univ I) (fun i _ hi => by simp [put_not u hi]), ←sum_coe_sort]
  apply sum_congr rfl
  intro x _
  rw [put_mem u x.property]

def Admits (B : RealBox ι) (I : Finset ι) : Prop :=
  0 < B.K ∧ (∀ i, 0 ≤ B.mass i) ∧
  ∀ S : Set ι, S.Nonempty → S ⊆ I →
    (∀ e ∈ B.bonds, e.1 ∈ S ↔ e.2 ∈ S) → ∃ i ∈ S, 0 < B.mass i

omit [DecidableEq ι] [Fintype ι] in
lemma admits_all (h : B.Grounded) (I : Finset ι) : Admits B I :=
  ⟨h.1,h.2.1,fun S hs _ => h.2.2 S hs⟩

omit [DecidableEq ι] [Fintype ι] in
lemma Admits.mono (h : Admits B I) (hJ : J ⊆ I) : Admits B J :=
  ⟨h.1,h.2.1,fun S hs he => h.2.2 S hs (fun _ hu => hJ (he hu))⟩

omit [DecidableEq ι] in
lemma Admits.q0 (h : Admits B I) (x : ι → ℝ) : 0 ≤ B.q x :=
  add_nonneg (sum_nonneg fun i _ => mul_nonneg (h.2.1 i) (sq_nonneg _))
    (sum_nonneg fun _ _ => mul_nonneg h.1.le (sq_nonneg _))

lemma Admits.lower (h : Admits B I) : ∃ c : ℝ, 0 < c ∧ ∀ u, c * sqnorm u ≤ B.q (put I u) := by
  let G := {B with mass := fun i => if i ∈ I then B.mass i else 1}
  have hg : G.Grounded := by
    refine ⟨h.1,fun i => ?_,?_⟩
    · simp only [G]; split <;> first | exact h.2.1 _ | exact zero_le_one
    intro S hs he
    by_cases ht : S ⊆ I
    · obtain ⟨i,hi,hp⟩ := h.2.2 S hs ht he
      exact ⟨i,hi,by simp [G,show i ∈ I from ht hi,hp]⟩
    obtain ⟨i,hi,hp⟩ := Set.not_subset.mp ht
    exact ⟨i,hi,by simp [G,show i ∉ I from hp]⟩
  obtain ⟨c,hc,hd⟩ := G.coercive hg
  refine ⟨c,hc,fun u => ?_⟩
  rw [←put_sq u]
  apply (hd _).trans
  unfold q
  apply add_le_add_left
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ I
  · simp [G,hi]
  · simp [put_not u hi]

def fibre (B : RealBox ι) (I : Finset ι) (y : ι → ℝ) := ∫ u,B.weight (y + put I u)

lemma Admits.integrable (h : Admits B I) (ha : ∀ i, 0 ≤ B.activity i) (y θ : ι → ℝ) :
    Integrable ((B.aligned ha).fiber (put I).toAddMonoidHom y θ) := by
  obtain ⟨c,hc,hd⟩ := h.lower
  have hm := (put I).continuous_of_finiteDimensional.measurable
  apply ((integrable_radial (ι:=I) (by positivity : 0 < c/4)).const_mul
    (Real.exp ((∑ i,B.activity i) + B.q y / 2))).mono'
    ((B.aligned ha).fiber_meas _ _ _ hm).aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_pos ((B.aligned ha).fiber_pos _ _ _ _),Aligned.fiber,
    Aligned.weight,←Real.exp_add,Real.exp_le_exp]
  have he := B.par (y + put I u) y
  rw [add_sub_cancel_left] at he
  have ht : (∑ i,B.activity i * Real.cos ((y + put I u) i + θ i)) ≤ ∑ i,B.activity i :=
    sum_le_sum fun i _ => mul_le_of_le_one_right (ha _) (Real.cos_le_one _)
  change (∑ i,B.activity i * Real.cos ((y + put I u) i + θ i)) - B.q (y + put I u) / 2 ≤ _
  linarith only [hd u,he,h.q0 (y+put I u+y),ht]

lemma Admits.weight_int (h : Admits B I) (ha : ∀ i, 0 ≤ B.activity i) (y : ι → ℝ) :
    Integrable (fun u => B.weight (y + put I u)) := by
  have hc := h.integrable ha y 0
  change Integrable (fun u => (B.aligned ha).weight 0 (y + put I u)) at hc
  rw [B.aligned_weight ha] at hc
  exact hc

lemma Admits.pos (h : Admits B I) (ha : ∀ i, 0 ≤ B.activity i) (y : ι → ℝ) :
    0 < fibre B I y := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => (B.weight_pos _).le)
    (h.weight_int ha y)).mpr
  rw [show Function.support (fun u => B.weight (y + put I u)) = Set.univ from
    Set.eq_univ_of_forall fun _ => (B.weight_pos _).ne']
  exact Measure.measure_univ_pos.mpr (NeZero.ne volume)

end Debye.Pins
