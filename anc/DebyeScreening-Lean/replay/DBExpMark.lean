import DBFinite
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Absolute vertex exponential controls. The uniform condition is eventual
in each weight and real exponential parameter, with no simultaneous choice
across all weights. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye

variable {ι : Type*}

def HasVertexExp (μ : Law) : Prop :=
  ∀ w : Weight, ∀ t : ℝ, 0 < t → Integrable (fun a : Sample => Real.exp (t * ‖a.2 w‖)) μ

def UniformVertexExp (μ : ι → Law) (l : Filter ι) : Prop :=
  ∀ w : Weight, ∀ t : ℝ, 0 < t → ∃ C : ℝ, ∀ᶠ i in l,
   Integrable (fun a : Sample => Real.exp (t * ‖a.2 w‖)) (μ i) ∧
   (∫ a, Real.exp (t * ‖a.2 w‖) ∂μ i) ≤ C

theorem hasVertexExp_const (μ : Law) :
    UniformVertexExp (fun _ : Unit => μ) ⊤ ↔ HasVertexExp μ := by
  constructor
  · intro h w t ht
    obtain ⟨C,hC⟩ := h w t ht
    exact hC.exists.choose_spec.1
  · intro h w t ht
    exact ⟨_, Eventually.of_forall fun _ => ⟨h w t ht, le_rfl⟩⟩

def absoluteMark (w : Weight) (a : Sample) := ‖a.2 w‖

theorem absoluteMark_meas (w : Weight) : Measurable (absoluteMark w) :=
  ((measurable_pi_apply w).comp measurable_snd).norm

def totalMark {k : ℕ} (w : Fin k → Weight) (a : Sample) := ∑ r, absoluteMark (w r) a

theorem totalMark_meas {k : ℕ} (w : Fin k → Weight) : Measurable (totalMark w) :=
  Finset.measurable_sum _ (fun r _ => absoluteMark_meas (w r))

lemma totalMark_nonneg {k : ℕ} (w : Fin k → Weight) (a : Sample) : 0 ≤ totalMark w a :=
  sum_nonneg fun _ _ => norm_nonneg _

lemma vertexProd_abs {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight) (a : Sample) :
    ‖vertexProd s w a‖ ≤ Real.exp (totalMark w a) := by
  rw [vertexProd, totalMark, norm_prod, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  have hn : ‖signed (a.2 (w i)) (s i)‖ = absoluteMark (w i) a := by
    cases s i <;> simp [absoluteMark, signed]
  rw [hn]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

namespace ExpMark
variable {μ : ι → Law} {l : Filter ι}

def Budget (μ : ι → Law) (l : Filter ι) (F : Sample → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l, Integrable F (μ i) ∧ (∫ a, F a ∂μ i) ≤ C

theorem Budget.add {F G : Sample → ℝ} (h : Budget μ l F) (k : Budget μ l G) :
    Budget μ l (F+G) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := k
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with i hi hj
  exact ⟨hi.1.add hj.1, (integral_add hi.1 hj.1).le.trans (add_le_add hi.2 hj.2)⟩

theorem Budget.dom {F G : Sample → ℝ} (h : Budget μ l F) (hm : Measurable G)
    (hg : ∀ a, ‖G a‖ ≤ F a) : Budget μ l G := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hC] with i hi
  have hG := hi.1.mono' hm.aestronglyMeasurable (Eventually.of_forall hg)
  exact ⟨hG, (integral_mono hG hi.1 fun a => (le_abs_self _).trans (hg a)).trans hi.2⟩

theorem Budget.exp_add {F G : Sample → ℝ} (hF : Measurable F) (hG : Measurable G)
    (h : Budget μ l (fun a => Real.exp (2*F a)))
    (k : Budget μ l (fun a => Real.exp (2*G a))) :
    Budget μ l (fun a => Real.exp (F a + G a)) := by
  refine (h.add k).dom ((hF.add hG).exp) ?_
  intro a
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total (F a) (G a) with hw|hw
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le

variable [∀ i, IsProbabilityMeasure (μ i)]

theorem exp_total (h : UniformVertexExp μ l) {k : ℕ} (w : Fin k → Weight)
    (t : ℝ) (ht : 0 < t) : Budget μ l (fun a => Real.exp (t * totalMark w a)) := by
  induction k generalizing t with
  | zero =>
    refine ⟨1, Eventually.of_forall fun i => ?_⟩
    simp [totalMark]
  | succ k ih =>
    have h₁ := h (w 0) (2*t) (by positivity)
    have h₂ := ih (Fin.tail w) (2*t) (by positivity)
    have he : (fun a => t * totalMark w a) =
        fun a => t * absoluteMark (w 0) a + t * totalMark (Fin.tail w) a := by
      funext a
      rw [totalMark, Fin.sum_univ_succ, mul_add]
      rfl
    simp_rw [show ∀ a, t * totalMark w a =
        t * absoluteMark (w 0) a + t * totalMark (Fin.tail w) a from fun a => congrFun he a]
    refine Budget.exp_add (measurable_const.mul (absoluteMark_meas (w 0)))
      (measurable_const.mul (totalMark_meas (Fin.tail w))) ?_ ?_
    · simp only [← mul_assoc]; exact h₁
    · simp only [← mul_assoc]; exact h₂


theorem exp_pair (h : UniformVertexExp μ l) {k : ℕ} (w : Fin k → Weight) (v : Weight)
    {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    Budget μ l (fun a => Real.exp (u * totalMark w a + t * absoluteMark v a)) := by
  refine Budget.exp_add (measurable_const.mul (totalMark_meas w))
    (measurable_const.mul (absoluteMark_meas v)) ?_ ?_
  · simp only [← mul_assoc]
    exact exp_total h w _ (by positivity)
  · simp only [← mul_assoc]
    exact h v _ (by positivity)

end ExpMark

variable {μ : Law} [IsProbabilityMeasure μ]

lemma HasVertexExp.exp_pair (h : HasVertexExp μ) {k : ℕ} (w : Fin k → Weight) (v : Weight)
    {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    Integrable (fun a => Real.exp (u * totalMark w a + t * absoluteMark v a)) μ := by
  obtain ⟨_,hC⟩ := ExpMark.exp_pair ((hasVertexExp_const μ).mpr h) w v hu ht
  exact hC.exists.choose_spec.1

lemma HasVertexExp.exp_total (h : HasVertexExp μ) {k : ℕ} (w : Fin k → Weight)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun a => Real.exp (t * totalMark w a)) μ := by
  obtain ⟨_,hC⟩ := ExpMark.exp_total ((hasVertexExp_const μ).mpr h) w t ht
  exact hC.exists.choose_spec.1

lemma HasVertexExp.moment (h : HasVertexExp μ) {k : ℕ} (s : Fin k → Bool)
    (w : Fin k → Weight) : Integrable (vertexProd s w) μ := by
  have hi := h.exp_total w zero_lt_one
  simp only [one_mul] at hi
  exact hi.mono' (measurable_vertexProd s w).aestronglyMeasurable
    (Eventually.of_forall (vertexProd_abs s w))

end Debye

