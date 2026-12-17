import DBSourceLimit
import DBFiniteLinear
import DBSusceptibility
import DBLapDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! It is enough to control the bounded angle deficit of each *fixed*
test, not the norm of the random distribution. Free walls require only
neutral test functions. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye
open Grid
variable {μ : Law} {n k : ℕ} {b : Wall} {C B δ : ℝ} {v : Square → Law}

def deficit (f : Test) (a : Sample) := ‖phase (a.1 f) - 1‖^2

def PhaseControl (b : Wall) (v : Square → Law) (C : ℝ) : Prop :=
  ∀ f : Test, (b = .D ∨ neutral f) → ∀ ε : ℝ, 0 < ε → ∀ᶠ q in Square.exhaust,
    (∫ a, deficit f a ∂v q) ≤ C * Test.mass f + ε

lemma deficit_int [IsProbabilityMeasure μ] (f : Test) : Integrable (deficit f) μ := by
  have hm := (show Continuous phase by unfold phase;fun_prop).measurable.comp (measurable_eval f)
  refine (integrable_const (4:ℝ)).mono'
    (((hm.sub measurable_const).norm.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun a => ?_)
  rw [deficit,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h := norm_sub_le (phase (a.1 f)) 1
  rw [phase_norm,norm_one] at h
  nlinarith [norm_nonneg (phase (a.1 f)-1)]

lemma deficit_bound (f : Test) (a : Sample) : deficit f a ≤ (a.1 f)^2 := by
  simpa only [deficit,phase,Real.norm_eq_abs,sq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=a.1 f)) 2

lemma FieldBudget.control [∀ q, IsProbabilityMeasure (v q)]
    (h : FieldBudget v Square.exhaust C) : PhaseControl b v C := by
  intro f _ ε hε
  filter_upwards [h f ε hε] with q hq
  exact (integral_mono (deficit_int f) hq.1 (deficit_bound f)).trans hq.2

lemma comb_neutral (c : Fin n → ℝ) (f : Fin n → Test)
    (hf : ∀ i, neutral (f i)) : neutral (Contour.comb c f) := by
  unfold neutral
  change (∫ x, ∑ i, c i * (f i).1 x) = 0
  rw [integral_finsetSum _ (fun i _ => (f i).integrable.const_mul (c i))]
  exact sum_eq_zero fun i _ => by
    rw [integral_const_mul,show (∫ x,(f i).1 x) = 0 from hf i,mul_zero]

lemma neutral.sub {f g : Test} (hf : neutral f) (hg : neutral g) :
    neutral (difference f g) := by
  unfold neutral at *
  rw [show (difference f g).1 = (fun x => f.1 x-g.1 x) from rfl,
    integral_sub f.integrable g.integrable,hf,hg,sub_self]

lemma approx_mix [IsProbabilityMeasure μ] (hl : RealLinear μ) (he : HasVertexExp μ)
    (c : Fin n → ℝ) (f : Fin n → Test) (s : Fin k → Bool) (w : Fin k → Weight)
    (g : Test) (hδ : 0 < δ)
    (hr : (∫ a, deficit (difference (Contour.comb c f) g) a ∂μ) ≤ C * δ^2)
    (hw : (∫ a, Real.exp (2*totalMark w a) ∂μ) ≤ B) :
    ‖Grid.charMixed μ c f s w - oneSource μ g s w‖ ≤ δ * (C+B) := by
  let r := difference (Contour.comb c f) g
  have hi := deficit_int (μ:=μ) r
  have hj := he.exp_total w (show 0 < (2:ℝ) from zero_lt_two)
  have h₁ := Grid.probeMix_int c f s w he
  have h₂ : Integrable (fun a => phase (RealField g a)*vertexProd s w a) μ := by
    have hx := Grid.probeMix_int (fun _ : Fin 1 => (1:ℝ)) (fun _ => g) s w he
    unfold Grid.probeMix at hx
    simpa only [Fintype.sum_unique,one_mul] using hx
  rw [Grid.charMixed,oneSource,← integral_sub h₁ h₂]
  refine le_trans (norm_integral_le_of_norm_le
    ((hi.div_const δ).add (hj.const_mul δ)) ?_) ?_
  · filter_upwards [hl.combo c f,hl.diff (Contour.comb c f) g] with a ha hb
    change a.1 r = a.1 (Contour.comb c f) - a.1 g at hb
    change ‖phase (∑ i,c i * a.1 (f i)) * vertexProd s w a -
      phase (a.1 g) * vertexProd s w a‖ ≤ deficit r a / δ + δ * Real.exp (2*totalMark w a)
    rw [←ha,←sub_mul,show a.1 (Contour.comb c f) = a.1 r + a.1 g by linarith,
      phase_add,←sub_one_mul,norm_mul,norm_mul,phase_norm,mul_one, deficit,
      two_mul (totalMark w a),Real.exp_add]
    apply (mul_le_mul_of_nonneg_left (vertexProd_abs s w a) (norm_nonneg _)).trans
    field_simp
    nlinarith [sq_nonneg (‖phase (a.1 r) - 1‖-δ*Real.exp (totalMark w a)),
      mul_nonneg (norm_nonneg (phase (a.1 r)-1)) (mul_pos hδ (Real.exp_pos (totalMark w a))).le]
  · simp only [Pi.add_apply]
    rw [integral_add (hi.div_const δ) (hj.const_mul δ), integral_div, integral_const_mul]
    rw [mul_add]
    refine add_le_add ((div_le_iff₀ hδ).mpr ?_) (mul_le_mul_of_nonneg_left hw hδ.le)
    exact hr.trans_eq (by ring)
end Debye
