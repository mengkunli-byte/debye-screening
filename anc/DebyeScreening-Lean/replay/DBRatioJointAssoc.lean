import DBRatioMarkedRadial
import DBRatioEvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Full signed positive association of the Edwards–Sokal law
    for the magnitude field and the open bonds. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye
variable {Ω : Type*} 

private def clip (f : Ω → ℝ) (n : ℕ) (x : Ω) := max (f x) (-(n:ℝ))

private lemma clip_le (f : Ω → ℝ) (n : ℕ) (x : Ω) : ‖clip f n x‖ ≤ ‖f x‖ := by
  simp only [Real.norm_eq_abs,clip]
  apply abs_le.mpr
  exact ⟨(neg_abs_le _).trans (le_max_left _ _),
    max_le (le_abs_self _) ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (abs_nonneg _))⟩

private lemma clip_lim (f : Ω → ℝ) (x : Ω) :
    Tendsto (fun n => clip f n x) atTop (𝓝 (f x)) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (-f x)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (max_eq_left (neg_le.mp (hm.trans (Nat.cast_le.mpr hn)))).symm

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma clip_int {f : Ω → ℝ} (hf : Integrable f μ) (n : ℕ) :
    Integrable (clip f n) μ :=
  hf.sup (integrable_const _)

private lemma integral_clip {f : Ω → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n => ∫ x,clip f n x ∂μ) atTop (𝓝 (∫ x,f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (clip_int hf n).aestronglyMeasurable) hf.norm
    (fun n => ae_of_all _ (clip_le f n)) (ae_of_all _ (clip_lim f))

private lemma shift_cmp {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hp : Integrable (f*g) μ) (a : ℝ)
    (ht : (∫ x, f x+a ∂μ) * (∫ x, g x+a ∂μ) ≤ ∫ x,(f x+a)*(g x+a) ∂μ) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x,(f*g) x ∂μ := by
  have he : (fun x => (f x+a)*(g x+a)) =
      fun x => (f*g) x + f x*a + g x*a + a*a := by funext x; simp only [Pi.mul_apply]; ring
  rw [he, integral_add (f:=fun x => (f*g) x + f x*a + g x*a)
    (g:=fun _ => a*a) ((hp.add (hf.mul_const a)).add (hg.mul_const a)) (integrable_const _),
    integral_add (f:=fun x => (f*g) x + f x*a) (g:=fun x => g x*a)
      (hp.add (hf.mul_const a)) (hg.mul_const a),
    integral_add hp (hf.mul_const a), integral_mul_const, integral_mul_const,
    integral_add hf (integrable_const a),integral_add hg (integrable_const a)] at ht
  simp only [integral_const, probReal_univ, one_smul] at ht
  linarith only [ht]

theorem assoc_of_nonneg [Preorder Ω]
    (hc : ∀ {F G: Ω → ℝ}, 0 ≤ F → 0 ≤ G → Monotone F → Monotone G →
      Integrable F μ → Integrable G μ → Integrable (F*G) μ →
      (∫ x,F x ∂μ) * (∫ x,G x ∂μ) ≤ ∫ x,(F*G) x ∂μ) : PosAssoc μ := by
  intro f g mf mg hf hg hp
  have hbound (n : ℕ) (x : Ω) : ‖(clip f n * clip g n) x‖ ≤ ‖(f*g) x‖ := by
    simp only [Pi.mul_apply,norm_mul]
    exact mul_le_mul (clip_le f n x) (clip_le g n x) (norm_nonneg _) (norm_nonneg _)
  have hi (n : ℕ) : Integrable (clip f n * clip g n) μ :=
    hp.mono ((clip_int hf n).aestronglyMeasurable.mul
      (clip_int hg n).aestronglyMeasurable) (ae_of_all _ (hbound n))
  have ht := tendsto_integral_of_dominated_convergence (F:=fun n => clip f n * clip g n)
    (f:=f*g) (fun x => ‖(f*g) x‖) (fun n => (hi n).aestronglyMeasurable) hp.norm
    (fun n => ae_of_all _ (hbound n))
    (ae_of_all _ fun x => (clip_lim f x).mul (clip_lim g x))
  apply sub_nonneg.mpr
  apply le_of_tendsto_of_tendsto' ((integral_clip hf).mul (integral_clip hg)) ht
  intro n
  apply shift_cmp (clip_int hf n) (clip_int hg n) (hi n) (n:ℝ)
  have pp (f : Ω → ℝ) : 0 ≤ (fun x => clip f n x + (n:ℝ)) :=
    fun x => neg_le_iff_add_nonneg.mp (le_max_right _ _)
  have mm (f : Ω → ℝ) (h : Monotone f) : Monotone (fun x => clip f n x + (n:ℝ)) :=
    fun _ _ l => add_le_add_left (max_le_max (h l) le_rfl) _
  apply hc (pp f) (pp g) (mm f mf) (mm g mg) ((clip_int hf n).add (integrable_const _))
    ((clip_int hg n).add (integrable_const _))
  convert (((hi n).add ((clip_int hf n).mul_const (n:ℝ))).add
      ((clip_int hg n).mul_const (n:ℝ))).add (integrable_const ((n:ℝ)*n)) using 1
  funext x
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

namespace RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι)

theorem absolute_assoc (h : B.Grounded) : PosAssoc B.absolute := by
  have := B.absolute_prob h
  exact assoc_of_nonneg (fun ha hb => B.absolute_cmp h ha hb)

end RealBox
end Debye
