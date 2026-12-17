import DBRatioOffer

/-! Insertion of a real density against any bounded exterior multiplier. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

variable {F : (ι → ℝ) → ℝ} {C : ℝ}

lemma Admits.weighted (h : Admits B S) (ha : ∀ i, 0 ≤ B.activity i)
    (hf : Measurable F) (hb : ∀ x, |F x| ≤ C) :
    Integrable (fun u => B.weight (put S u) * F (put S u)) := by
  have hi := h.weight_int ha 0
  simp only [zero_add] at hi
  refine (hi.mul_const C).mono'
    (hi.aestronglyMeasurable.mul (hf.comp (put S).continuous_of_finiteDimensional.measurable
      ).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (B.weight_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hb _) (B.weight_nonneg _)

lemma Admits.outside (h : Admits B S) (ha : ∀ i, 0 ≤ B.activity i)
    (hf : Measurable F) (hb : ∀ x, |F x| ≤ C)
    (hd : Disjoint I J) (he : I ∪ J = S) :
    (∫ v, ∫ u, B.weight (put J v + put I u) * F (put J v + put I u)) =
       ∫ w,B.weight (put S w) * F (put S w) := by
  subst S
  simpa only [zero_add] using
    (Pins.release (f:=fun x => B.weight x * F x) (y:=0) hd
      (by simpa only [zero_add] using h.weighted ha hf hb)).2

theorem Admits.insert_weight (h : Admits B S) (ha : ∀ i,0 ≤ B.activity i)
    (hx : X ⊆ I) (hi : I ⊆ S) (hf : Measurable F) (hb : ∀ x,|F x| ≤ C)
    (hin : ∀ u x, F (x + put I u) = F x) :
    (∫ w,B.weight (put S w) * (offer B I X (put S w) * F (put S w))) =
       ∫ w,B.weight (put (S \ X) w) * F (put (S \ X) w) := by
  let J := S \ I
  have hd : Disjoint I J := disjoint_sdiff
  have he : I ∪ J = S := by rw [union_comm];exact sdiff_union_of_subset hi
  have he' : (I \ X) ∪ J = S \ X := by
    ext i
    have h₁ : i ∈ X → i ∈ I := fun h => hx h
    have h₂ : i ∈ I → i ∈ S := fun h => hi h
    simp only [J,mem_union,mem_sdiff]
    tauto
  have ht := (h.mono hi).offer_bounds ha hx
  have hm : ∀ x, |offer B I X x * F x| ≤ rat B I X * C := by
    intro x
    rw [abs_mul,abs_of_pos (ht x).1]
    exact mul_le_mul (ht x).2 (hb x) (abs_nonneg _) ((ht x).1.le.trans (ht x).2)
  rw [← h.outside (F:=fun x => offer B I X x * F x) ha ((borel_offer B I X).mul hf) hm hd he,
      ← (h.mono sdiff_subset).outside ha hf hb (hd.mono_left sdiff_subset) he']
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have hi' (u : ↥(I \ X) → ℝ) :
      F (put J v + put (I \ X) u) = F (put J v) := by
    let w := put (I \ X) u
    let t : I → ℝ := fun i => w i
    have ht' : put I t = w := by
      ext i
      by_cases hm : i ∈ I
      · rw [put_mem t hm]
      rw [put_not t hm];exact (put_not u (fun h => hm (mem_sdiff.mp h).1)).symm
    rw [← show put I t = put (I \ X) u from ht',hin]
  have hh (u : I → ℝ) : offer B I X (put J v + put I u) =
      fibre B (I \ X) (put J v) / fibre B I (put J v) := by
    rw [offer,wipe_put,put_fixed hd]
  simp only [hh,hi',hin,integral_mul_const]
  change fibre B I (put J v) * (_ / _ * _) = fibre B (I \ X) (put J v) * _
  rw [←mul_assoc,mul_div_cancel₀ _ ((h.mono hi).pos ha _).ne']

end Debye.Pins
