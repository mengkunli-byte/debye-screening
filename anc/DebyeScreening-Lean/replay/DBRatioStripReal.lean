import DBFreeStrip
import DBRatioESEval
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Unbounded nonnegative periodic payoffs. The finite-level test is
bounded; integrability on the real strip is then proved, not postulated. -/
open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace Debye.Grid
open RealBox
variable {n : ℕ} {d A : ℝ}

lemma strip_unbounded (p : Site n) (hd : 0 < d) (ha : 0 ≤ A)
    (F : Heights n → ℝ) (hf : Measurable F) (h0 : ∀ x,0≤F x)
    (hp : ∀ (x : Heights n) (k : ℤ),F (fun i => x i+2*Real.pi*k)=F x)
    (hi : Integrable F (freeLaw p d A)) :
    IntegrableOn (fun x => (box n d A 0 .N).weight x * F x) (strip p) ∧
    (∫ x in strip p,(box n d A 0 .N).weight x * F x) =
      stripZ p d A * (∫ x,F x ∂freeLaw p d A) := by
  let S (k : ℕ) := {x | F x ≤ (k:ℝ)+1}
  have hc (μ : Measure (Heights n)) : AECover μ atTop S := by
    refine ⟨ae_of_all _ fun x => ?_,fun _ => measurableSet_le hf measurable_const⟩
    obtain ⟨k,hk⟩ := exists_nat_gt (F x)
    filter_upwards [eventually_ge_atTop k] with j hj
    exact (hk.le.trans (Nat.cast_le.mpr hj)).trans (le_add_of_nonneg_right zero_le_one)
  let μ : Measure (Heights n) := volume.restrict (strip p)
  let G (x : Heights n) := (box n d A 0 .N).weight x * F x
  have hG (k : ℕ) : IntegrableOn G (S k) μ ∧
      (∫ x in S k,G x ∂μ) = stripZ p d A * (∫ x in S k,F x ∂freeLaw p d A) := by
    let T := fun x => (S k).indicator F x / ((k:ℝ)+1)
    have hm := (hc μ).measurableSet k
    have ht : Measurable T := (hf.indicator hm).div_const _
    have hs : 0 < (k:ℝ)+1 := by positivity
    have hb (x) : 0≤T x ∧ T x≤1 := by
      unfold T
      by_cases hx : x∈S k
      · rw [Set.indicator_of_mem hx]
        exact ⟨div_nonneg (h0 _) hs.le,(div_le_one hs).mpr hx⟩
      simp [hx]
    have hper (x : Heights n) (j : ℤ) : T (fun i => x i+2*Real.pi*j) = T x := by
      simp only [T,Set.indicator_apply,S,Set.mem_ofPred_eq,hp]
    have hw : (fun x => (box n d A 0 .N).weight x * T x) =
        fun x => (S k).indicator G x / ((k:ℝ)+1) := by
      ext x
      by_cases hx : x∈S k <;> simp [hx,G,T,mul_div_assoc]
    constructor
    · have hu : Integrable (fun x => (box n d A 0 .N).weight x * T x) μ :=
        bounded_product (strip_int p hd ha) ht (fun x => by rw [abs_of_nonneg (hb x).1];exact (hb x).2)
      rw [hw] at hu
      have hu' := hu.mul_const ((k:ℝ)+1)
      simp only [div_mul_cancel₀ _ hs.ne'] at hu'
      exact (integrable_indicator_iff hm).mp hu'
    have hu := strip_eval p hd ha T ht hper hb
    rw [hw,integral_div,integral_indicator hm] at hu
    unfold T at hu
    rw [integral_div,integral_indicator hm,←mul_div_assoc] at hu
    exact (div_left_inj' hs.ne').mp hu
  have he : Tendsto (fun k => ∫ x in S k,G x ∂μ) atTop
      (𝓝 (stripZ p d A * (∫ x,F x ∂freeLaw p d A))) := by
    simp_rw [fun k => (hG k).2]
    exact ((hc _).integral_tendsto_of_countably_generated hi).const_mul _
  have hh := (hc μ).integrable_of_integral_tendsto_of_nonneg_ae _
    (fun k => (hG k).1) (ae_of_all _ fun x =>
      mul_nonneg ((box n d A 0 .N).weight_nonneg x) (h0 x)) he
  exact ⟨hh,(hc μ).integral_eq_of_tendsto _ hh he⟩

end Debye.Grid
