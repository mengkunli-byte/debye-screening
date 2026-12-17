import DBPinDom

/-!
# Splitting at real pins
The normalization by B.weight 0 removes the constant contribution
from all the sites that are held fixed in both factors.
-/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T : Finset ι} {B : RealBox ι}
  {F G : (ι → ℝ) → ℝ}

structure Split (B : RealBox ι) (I J : Finset ι) : Prop where
  dis : Disjoint I J
  no : ∀ e ∈ B.bonds, e.1 ∈ I → e.2 ∉ J
  rev : ∀ e ∈ B.bonds, e.2 ∈ I → e.1 ∉ J

omit [Fintype ι] [DecidableEq ι] in
lemma Split.mono (h : Split B I J) (hi : S ⊆ I) (hj : T ⊆ J) : Split B S T :=
  ⟨Disjoint.mono hi hj h.dis,fun e he hu hv => h.no e he (hi hu) (hj hv),
    fun e he hu hv => h.rev e he (hi hu) (hj hv)⟩

omit [Fintype ι] [DecidableEq ι] in
lemma Split.symm (h : Split B I J) : Split B J I :=
  ⟨h.dis.symm,fun e he hu hv => h.rev e he hv hu,fun e he hu hv => h.no e he hv hu⟩

lemma Split.weight (h : Split B I J) (x : I → ℝ) (y : J → ℝ) :
    B.weight (put I x + put J y) * B.weight 0 =
      B.weight (put I x) * B.weight (put J y) := by
  have hp (i : ι) : put I x i = 0 ∨ put J y i = 0 := by
    by_cases hi : i ∈ I
    · exact Or.inr (put_not _ (disjoint_left.mp h.dis hi))
    · exact Or.inl (put_not _ hi)
  have hu (e) (he : e ∈ B.bonds) :
      put I x e.1 = 0 ∧ put I x e.2 = 0 ∨ put J y e.1 = 0 ∧ put J y e.2 = 0 := by
    by_cases hi : e.1 ∈ I
    · exact Or.inr ⟨put_not _ (disjoint_left.mp h.dis hi),put_not _ (h.no _ he hi)⟩
    by_cases hj : e.2 ∈ I
    · exact Or.inr ⟨put_not _ (h.rev _ he hj),put_not _ (disjoint_left.mp h.dis hj)⟩
    exact Or.inl ⟨put_not _ hi,put_not _ hj⟩
  have ha : B.phaseSum (put I x + put J y) + B.phaseSum 0 =
      B.phaseSum (put I x) + B.phaseSum (put J y) := by
    unfold phaseSum
    rw [← sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases hp i with h|h <;> simp [h,add_comm]
  have hq : B.q (put I x + put J y) + B.q 0 =
      B.q (put I x) + B.q (put J y) := by
    unfold q
    rw [add_add_add_comm,add_add_add_comm (∑ i,B.mass i * (put I x i)^2)]
    simp only [← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i _
      rcases hp i with h|h <;> simp [h]
    · apply sum_congr rfl
      intro e he
      rcases hu e he with ⟨h,g⟩|⟨h,g⟩ <;> simp [h,g]
  rw [RealBox.weight,RealBox.weight,RealBox.weight,RealBox.weight,
    ←Real.exp_add,←Real.exp_add]
  congr 1
  linarith

lemma Split.int (h : Split B I J)
    (hi : Integrable (fun u => B.weight (put (I ∪ J) u) * (F*G) (put (I ∪ J) u)))
    (hf : TestOn F I) (hg : TestOn G J) :
    (∫ u, B.weight (put (I ∪ J) u) * (F*G) (put (I ∪ J) u)) * B.weight 0 =
      (∫ u,B.weight (put I u) * F (put I u)) * (∫ v,B.weight (put J v) * G (put J v)) := by
  have he := (release (f:=fun x => B.weight x * (F*G) x) (y:=0) h.dis
    (by simpa only [zero_add] using hi)).2
  simp only [zero_add] at he
  have hh (v : J → ℝ) (u : I → ℝ) : B.weight (put J v + put I u) *
      (F*G) (put J v + put I u) * B.weight 0 =
      B.weight (put I u)*F (put I u) * (B.weight (put J v)*G (put J v)) := by
    have hx : F (put I u + put J v) = F (put I u) :=
      hf.same _ _ fun _ hm => by simp [put_not v (disjoint_left.mp h.dis hm)]
    have hy : G (put I u + put J v) = G (put J v) :=
      hg.same _ _ fun _ hm => by simp [put_not u (disjoint_right.mp h.dis hm)]
    rw [add_comm,Pi.mul_apply,hx,hy,mul_right_comm,h.weight]
    ring
  rw [←he,← integral_mul_const]
  simp_rw [← integral_mul_const,hh]
  simp_rw [integral_mul_const]
  rw [integral_const_mul]

omit [DecidableEq ι] [Fintype ι] in
lemma test_one (I : Finset ι) : TestOn 1 I := by
  exact ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl,fun _ _ _ => rfl⟩

lemma Split.fibre (h : Split B I J) (hs : Admits B (I ∪ J)) (ha : ∀ i,0 ≤ B.activity i) :
    fibre B (I ∪ J) 0 * B.weight 0 = fibre B I 0 * fibre B J 0 := by
  simpa only [Pins.fibre,zero_add,mul_one,Pi.one_apply] using
    h.int (((test_one I).mul (test_one J)).int hs ha) (test_one I) (test_one J)

theorem Split.probe (h : Split B I J) (hs : Admits B (I ∪ J)) (ha : ∀ i,0 ≤ B.activity i)
    (hf : TestOn F I) (hg : TestOn G J) :
    probe B (I ∪ J) (F*G) = probe B I F * probe B J G := by
  unfold Pins.probe
  rw [div_mul_div_comm,← h.int ((hf.mul hg).int hs ha) hf hg,← h.fibre hs ha,
    mul_div_mul_right _ _ (B.weight_pos _).ne']

end Debye.Pins
