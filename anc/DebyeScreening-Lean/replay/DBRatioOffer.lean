import DBRatioGTrim

/-! A pin likelihood above a specified exterior configuration. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

def offer (B : RealBox ι) (I X : Finset ι) (x : ι → ℝ) :=
  fibre B (I\X) (wipe I x) / fibre B I (wipe I x)

lemma borel_fibre (B : RealBox ι) (I : Finset ι) : Measurable (fibre B I) := by
  have he : Continuous (fun z : (ι → ℝ) × (I → ℝ) => B.weight (z.1 + put I z.2)) :=
    B.weight_cont.comp (continuous_fst.add
      ((put I).continuous_of_finiteDimensional.comp continuous_snd))
  exact (he.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

lemma borel_offer (B : RealBox ι) (I X : Finset ι) : Measurable (offer B I X) :=
  ((borel_fibre B _).comp (wipe_cont I).measurable).div
    ((borel_fibre B _).comp (wipe_cont I).measurable)

lemma Admits.offer_bounds (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i) (hx : X ⊆ I)
    (x : ι → ℝ) : 0 < offer B I X x ∧ offer B I X x ≤ rat B I X := by
  have hu : I \ X ∪ X = I := sdiff_union_of_subset hx
  have he := (show Admits B (I \ X ∪ X) by rwa [hu]).pin_ratio ha sdiff_disjoint (wipe I x)
  rw [hu,mul_comm (fibre B I (wipe I x))] at he
  exact ⟨div_pos ((h.mono sdiff_subset).pos ha _) (h.pos ha _),
    (div_le_div_iff₀ (h.pos ha _) (h.pos ha 0)).mpr he⟩

omit [Fintype ι] in
lemma wipe_put (u : I → ℝ) (x : ι → ℝ) : wipe I (x + put I u) = wipe I x := by
  ext i
  by_cases hi : i ∈ I
  · simp [wipe,hi]
  simp [wipe,hi,put_not u hi]

omit [Fintype ι] in
lemma put_fixed (h : Disjoint I J) (v : J → ℝ) : wipe I (put J v) = put J v := by
  ext i
  by_cases hi : i ∈ I
  · simp [wipe,hi,put_not v (disjoint_left.mp h hi)]
  simp [wipe,hi]

lemma Split.wgt (h : Split B I J) (x : I → ℝ) (y : J → ℝ) (z : ι → ℝ) :
    B.weight (z + put I x + put J y) * B.weight z =
      B.weight (z + put I x) * B.weight (z + put J y) := by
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
  have ha : B.phaseSum (z + put I x + put J y) + B.phaseSum z =
      B.phaseSum (z + put I x) + B.phaseSum (z + put J y) := by
    unfold RealBox.phaseSum
    rw [← sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases hp i with h|h <;> simp [h,add_comm]
  have hq : B.q (z + put I x + put J y) + B.q z =
      B.q (z + put I x) + B.q (z + put J y) := by
    unfold RealBox.q
    rw [add_add_add_comm,add_add_add_comm (∑ i,B.mass i * ((z + put I x) i)^2)]
    simp only [← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i _
      rcases hp i with h|h <;> simp [h,add_comm]
    · apply sum_congr rfl
      intro e he
      rcases hu e he with ⟨h,g⟩|⟨h,g⟩ <;> simp [h,g,add_comm]
  rw [RealBox.weight,RealBox.weight,RealBox.weight,RealBox.weight,
    ←Real.exp_add,←Real.exp_add]
  congr 1
  linarith

lemma Split.scale (h : Split B I J) (u : I → ℝ) (x : ι → ℝ) :
    Pins.fibre B J (x + put I u) * B.weight x =
    B.weight (x + put I u) * Pins.fibre B J x := by
  simp only [Pins.fibre,←integral_mul_const,←integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun v => h.wgt u v x)

lemma Split.invariant (h : Split B I J) (Y : Finset ι) (u : I → ℝ) (x : ι → ℝ) :
    offer B J Y (x + put I u) = offer B J Y x := by
  have he : wipe J (x + put I u) = wipe J x + put I u := by
    ext i
    by_cases hi : i ∈ J
    · simp [wipe,hi,put_not u (disjoint_right.mp h.dis hi)]
    simp [wipe,hi]
  rw [offer,he,offer,←mul_div_mul_right _ _ (B.weight_pos (wipe J x)).ne',
    (h.mono (Subset.refl _) sdiff_subset).scale,h.scale,
    mul_div_mul_left _ _ (B.weight_pos _).ne']

end Debye.Pins
