import DBGridMix
import DBExpMark
import DBRealLimit

/-! Signed moments with an arbitrary real Fourier insertion control all
polynomials of the complex marked field. Uniform exponential tails are
only needed when passing from polynomials to bounded Fourier probes. -/
open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
noncomputable section
namespace Debye

theorem vertexProd_append {i j : ℕ} (s : Fin i → Bool) (t : Fin j → Bool)
    (w : Fin i → Weight) (v : Fin j → Weight) (a : Sample) :
    vertexProd (Fin.append s t) (Fin.append w v) a = vertexProd s w a * vertexProd t v a := by
  simp only [vertexProd,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

/-- Finite linear combinations of monomials, with independent conjugate signs. -/
inductive MarkPoly : (Sample → ℂ) → Prop
  | basis {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight) : MarkPoly (vertexProd s w)
  | scale {P : Sample → ℂ} (z : ℂ) (hp : MarkPoly P) : MarkPoly (fun a => z * P a)
  | add {P Q : Sample → ℂ} (hp : MarkPoly P) (hq : MarkPoly Q) : MarkPoly (fun a => P a + Q a)

namespace MarkPoly

variable {P Q : Sample → ℂ}

theorem one : MarkPoly (fun _ => 1) := by
  convert basis (k:=0) (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Weight) using 1
  funext x; simp [vertexProd]

theorem const (z : ℂ) : MarkPoly (fun _ => z) := by simpa using scale z one

theorem sub (h : MarkPoly P) (k : MarkPoly Q) : MarkPoly (fun a => P a - Q a) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.scale (-1))

theorem mul (h : MarkPoly P) (k : MarkPoly Q) : MarkPoly (fun a => P a * Q a) := by
  induction h with
  | basis s w =>
    induction k with
    | basis t v =>
      rw [show (fun a => vertexProd s w a * vertexProd t v a) =
          vertexProd (Fin.append s t) (Fin.append w v) from
            funext fun a => (vertexProd_append s t w v a).symm]
      exact basis _ _
    | scale z _ ih => simpa only [mul_left_comm] using ih.scale z
    | add _ _ ih ik => simpa only [mul_add] using ih.add ik
  | scale z _ ih => simpa only [mul_assoc] using ih.scale z
  | add _ _ ih ik => simpa only [add_mul] using ih.add ik

theorem pow (h : MarkPoly P) (n : ℕ) : MarkPoly (fun a => P a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem finite_sum {I : Type} (S : Finset I) {u : I → Sample → ℂ} (hu : ∀ i, MarkPoly (u i)) :
    MarkPoly (fun a => ∑ i ∈ S, u i a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using const 0
  | @insert i S hi ih => simpa only [sum_insert hi] using (hu i).add ih

theorem entry (w : Weight) : MarkPoly (fun a => a.2 w) := by
  convert basis (k:=1) (fun _ => true) (fun _ => w) using 1
  funext x; simp [vertexProd,signed]

theorem conj_entry (w : Weight) : MarkPoly (fun a => conj (a.2 w)) := by
  convert basis (k:=1) (fun _ => false) (fun _ => w) using 1
  funext x; simp [vertexProd,signed]

theorem re_entry (w : Weight) : MarkPoly (fun a => ((a.2 w).re : ℂ)) := by
  convert ((entry w).add (conj_entry w)).scale (1/2) using 1
  funext a; rw [Complex.re_eq_add_conj]; ring

theorem im_entry (w : Weight) : MarkPoly (fun a => ((a.2 w).im : ℂ)) := by
  convert ((entry w).sub (conj_entry w)).scale ((2*Complex.I)⁻¹) using 1
  funext a; rw [Complex.im_eq_sub_conj]; ring

theorem measurable (h : MarkPoly P) : Measurable P := by
  induction h with
  | basis s w => exact measurable_vertexProd s w
  | scale _ _ ih => exact measurable_const.mul ih
  | add _ _ ih ik => exact ih.add ik

theorem integrable {μ : Law} [IsProbabilityMeasure μ] (h : MarkPoly P)
    (he : HasVertexExp μ) : Integrable P μ := by
  induction h with
  | basis s w => exact he.moment _ _
  | scale _ _ ih => exact ih.const_mul _
  | add _ _ ih ik => exact ih.add ik

end MarkPoly

variable {α : Type} {l : Filter α} {v : α → Law} {μ : Law}

def MixedLimit (l : Filter α) (v : α → Law) (μ : Law) (b : Wall) : Prop :=
  ∀ (n k : ℕ) (c : Fin n → ℝ) (f : Fin n → Test) (s : Fin k → Bool) (w : Fin k → Weight),
    (b = .D ∨ ∀ i, neutral (f i)) →
    Tendsto (fun i => Grid.charMixed (v i) c f s w) l (𝓝 (Grid.charMixed μ c f s w))

def realAngle {n : ℕ} (c : Fin n → ℝ) (f : Fin n → Test) (a : Sample) :=
  phase (∑ i, c i * RealField (f i) a)

lemma measurable_angle {n : ℕ} (c : Fin n → ℝ) (f : Fin n → Test) : Measurable (realAngle c f) := by
  have hc : Continuous phase := by unfold phase; fun_prop
  exact hc.measurable.comp (Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (measurable_eval _))

lemma MarkPoly.mixed {n : ℕ} (c : Fin n → ℝ) (f : Fin n → Test)
    {P : Sample → ℂ} (hp : MarkPoly P) [IsProbabilityMeasure μ] (he : HasVertexExp μ) :
    Integrable (fun a => realAngle c f a * P a) μ :=
  (hp.integrable he).bdd_mul (c:=1) (measurable_angle c f).aestronglyMeasurable
    (ae_of_all _ fun _ => (Grid.phase_norm _).le)

theorem MixedLimit.poly {b : Wall} [∀ i, IsProbabilityMeasure (v i)] [IsProbabilityMeasure μ]
    (h : MixedLimit l v μ b) (hv : ∀ i, HasVertexExp (v i)) (he : HasVertexExp μ)
    {n : ℕ} (c : Fin n → ℝ) (f : Fin n → Test) (hf : b = .D ∨ ∀ i, neutral (f i))
    {P : Sample → ℂ} (hp : MarkPoly P) :
    Tendsto (fun i => ∫ a, realAngle c f a * P a ∂v i) l
      (𝓝 (∫ a, realAngle c f a * P a ∂μ)) := by
  induction hp with
  | basis s w => exact h _ _ c f s w hf
  | @scale P z hp ih =>
    have hscale (a : Sample) : realAngle c f a * (z * P a) = z * (realAngle c f a * P a) :=
      mul_left_comm _ _ _
    simp_rw [hscale, integral_const_mul]
    exact ih.const_mul _
  | @add P Q hp hq ih ik =>
    simp_rw [mul_add,integral_add (hp.mixed c f he) (hq.mixed c f he),
      integral_add (hp.mixed c f (hv _)) (hq.mixed c f (hv _))]
    exact ih.add ik
end Debye
