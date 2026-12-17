import DBRatioEffective
import DBRatioHardCov
import DBRatioConditional

/-! Second-moment order for arbitrary signed sources below previous zero
pins. This comparison is valid even when the original mass vanishes. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

lemma Admits.proper (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i) :
    (B.aligned ha).Proper (pure I) := by
  refine ⟨B.q_smul,h.q0,?_⟩
  obtain ⟨c,hc,hd⟩ := h.lower
  rintro ⟨k,u⟩ he
  have hu : u ≠ 0 := fun hh => he (Prod.ext (Subsingleton.elim _ _) hh)
  exact (mul_pos hc (sqnorm_pos hu)).trans_le (hd u)

def loss (B : RealBox ι) (I : Finset ι) (L : Module.Dual ℝ (ι → ℝ))
    (y : ι → ℝ) (u : I → ℝ) := B.weight (y + put I u) * L (y + put I u) ^ 2

lemma Admits.loss_int (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i)
    (L : Module.Dual ℝ (ι → ℝ)) (y : ι → ℝ) :
    Integrable (loss B I L y) := by
  have hi := (h.proper ha).risk_int y 0 L 0
  change Integrable (fun z : (Empty → ℤ) × (I → ℝ) =>
    (B.aligned ha).weight 0 (y + put I z.2) *
    (L (y + put I z.2) - 0)^2) (Measure.count.prod volume) at hi
  obtain ⟨k,hk⟩ := hi.prod_right_ae.exists
  simp only [B.aligned_weight ha,sub_zero] at hk
  exact hk

lemma loss_mixed (B : RealBox ι) (ha : ∀ i,0 ≤ B.activity i)
    (I : Finset ι) (L : Module.Dual ℝ (ι → ℝ)) (y : ι → ℝ) :
    (∫ x,(B.aligned ha).risk (Aligned.along (pure I)) y 0 L 0 x ∂mix Empty I) =
      ∫ u,loss B I L y u := by
  have h : (Measure.count : Measure (Empty → ℤ)).real Set.univ = 1 := by
    rw [Subsingleton.eq_univ_of_nonempty (Set.singleton_nonempty (0 : Empty → ℤ)) |>.symm]
    simp [Measure.real]
  change (∫ z : (Empty → ℤ) × (I → ℝ), (B.aligned ha).weight 0 (y + put I z.2) *
    (L (y + put I z.2) - 0)^2 ∂Measure.count.prod volume) = _
  simp only [B.aligned_weight ha,sub_zero]
  rw [integral_fun_snd (fun u => B.weight (y + put I u) * L (y + put I u) ^ 2),h,one_smul]
  rfl

lemma Admits.loss_order (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i)
    (L : Module.Dual ℝ (ι → ℝ)) (y : ι → ℝ) :
    fibre B I y * (∫ u,loss B I L 0 u) ≤ (∫ u,loss B I L y u) * fibre B I 0 := by
  have he := (h.proper ha).zero_optimal y 0 L 0
  rw [loss_mixed,loss_mixed,mixed_fibre,mixed_fibre,
    div_le_div_iff₀ (h.pos ha _) (h.pos ha _),mul_comm] at he
  exact he

lemma Admits.probe_sq (h : Admits B (I ∪ J)) (ha : ∀ i,0 ≤ B.activity i)
    (hd : Disjoint I J) (L : Module.Dual ℝ (ι → ℝ)) :
    probe B I (fun x => L x ^ 2) ≤ probe B (I ∪ J) (fun x => L x ^ 2) := by
  have hi := h.mono (subset_union_left (s₁:=I) (s₂:=J))
  have hm := h.release_zero ha hd
  have hr := Pins.release (f:=fun x => B.weight x * L x ^ 2) (y:=0) hd (h.loss_int ha L 0)
  simp only [zero_add] at hr
  rw [probe,probe,div_le_div_iff₀ (hi.pos ha 0) (h.pos ha 0),mul_comm,←hm.2,←hr.2,
     ← integral_mul_const,← integral_mul_const]
  apply integral_mono (hm.1.mul_const _) (hr.1.mul_const _)
  intro v
  simpa only [loss,zero_add] using hi.loss_order ha L (put J v)

theorem Admits.signed (h : Admits B S) (ha : ∀ i,0 ≤ B.activity i)
    (hi : I ⊆ S) (L : Module.Dual ℝ (ι → ℝ)) :
    probe B I (fun x => L x ^ 2) ≤ probe B S (fun x => L x ^ 2) := by
  have hu : I ∪ (S\I) = S := by rw [union_comm];exact sdiff_union_of_subset hi
  have ht := (show Admits B (I ∪ (S\I)) by rwa [hu]).probe_sq ha disjoint_sdiff L
  rwa [hu] at ht

end Debye.Pins
