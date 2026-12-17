import DBWindGauss
import DBWindFold
import Mathlib.MeasureTheory.Integral.Pi

/-! Uniform winding loss for real outer pins. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins.Winding
open RealBox

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] {I J S : Finset ι}
  {A B : RealBox ι} (W : Winding ι κ S)

def theta (c : ℝ) := ∫ n : ℤ,Real.exp (-c * (n : ℝ)^2) ∂Measure.count

lemma radial_sum (κ : Type) [Fintype κ] {c : ℝ} (hc : 0 < c) :
    HasSum (fun k : κ → ℤ => Real.exp (-c * ∑ i,(k i : ℝ)^2)) (theta c ^ Fintype.card κ) := by
  have hi := lattice_radial κ hc
  have he := integral_countable hi
  simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul] at he
  have h : (Measure.count : Measure (κ → ℤ)) =
      Measure.pi (fun _ : κ => (Measure.count : Measure ℤ)) := by
    refine Measure.ext_of_singleton fun _ => ?_
    simp
  have hs : Summable (fun k : κ → ℤ => Real.exp (-c * ∑ i,(k i : ℝ)^2)) := by
    rw [integrable_count_iff] at hi
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hi
  have hh : (∫ k : κ → ℤ,Real.exp (-c * ∑ i,(k i : ℝ)^2) ∂Measure.count) =
      theta c ^ Fintype.card κ := by
    rw [h]
    simp only [Finset.mul_sum, Real.exp_sum]
    rw [integral_fintype_prod_eq_prod (fun (_:κ) (x:ℤ) => Real.exp (-c * (x:ℝ)^2)),
      prod_const,card_univ]
    rfl
  rw [←hh,he]
  exact hs.hasSum

lemma theta_one {c : ℝ} (hc : 0 < c) : 1 ≤ theta c := by
  have h := radial_sum Unit hc
  rw [Fintype.card_unit,pow_one] at h
  have hl := h.summable.le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
  rw [h.tsum_eq] at hl
  simpa using hl

def Gap (B : RealBox ι) (I : Finset ι) (c : ℝ) :=
  ∀ (k : κ → ℤ) (u : I → ℝ),
    2*c * (∑ i,(k i : ℝ)^2) ≤ B.q (W.offset k+put I u)

lemma drain (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i) (hd : Disjoint I S)
    {c : ℝ} (hc : 0 < c) (hl : W.Gap B I c) :
    W.mass B I 0 ≤ theta c ^ Fintype.card κ * fibre B I 0 := by
  apply hasSum_le _ (W.series h ha hd 0) ((radial_sum κ hc).mul_right _)
  intro k
  rw [zero_add,neg_mul,Real.exp_neg,←div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _)]
  have ht := (admits_all h I).gauss ha (hl k)
  rwa [show 2*c * (∑ i,(k i : ℝ)^2) / 2 = c * (∑ i,(k i : ℝ)^2) by ring] at ht

theorem collar (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i) (hd : Disjoint I S)
    {c : ℝ} (hc : 0 < c) (hl : W.Gap B (I ∪ S)ᶜ c) :
    W.mass B Sᶜ 0 / B.Z ≤ theta c ^ Fintype.card κ * rat B Iᶜ S := by
  have h₁ : (I ∪ S)ᶜ ∪ I = Sᶜ := by
    ext i; have hi : i ∈ I → i ∉ S := fun h => disjoint_left.mp hd h; simp; tauto
  have h₂ : (I ∪ S)ᶜ ∪ S = Iᶜ := by
    ext i; have hi : i ∈ I → i ∉ S := fun h => disjoint_left.mp hd h; simp; tauto
  have h₃ : Disjoint (I ∪ S)ᶜ S := disjoint_of_subset_right subset_union_right disjoint_compl_left
  have h₄ : Disjoint (I ∪ S)ᶜ I := disjoint_of_subset_right subset_union_left disjoint_compl_left
  have hp := W.pin_order h ha (disjoint_union_left.mpr ⟨h₃,hd⟩) h₄
  rw [h₁,h₂,show Sᶜ ∪ S = univ from by ext; simp; tauto,fibre_all] at hp
  have he := (admits_all h Iᶜ).pos ha 0
  rw [rat,show Iᶜ \ S = (I ∪ S)ᶜ from by ext; simp,← mul_div_assoc,
    div_le_div_iff₀ (B.Z_pos h) he,mul_comm,mul_comm _ B.Z]
  exact hp.trans (mul_le_mul_of_nonneg_left (W.drain h ha h₃ hc hl) (B.Z_pos h).le)

end Debye.Pins.Winding

