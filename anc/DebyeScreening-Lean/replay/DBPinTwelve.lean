import DBPinMoment
import Mathlib.Analysis.Convex.Mul

/-! A tolerance estimate for a twelfth moment iteration; the coefficient
of the later scales must be strictly smaller than the dilation 2. -/
open Finset MeasureTheory Filter
noncomputable section
namespace Debye.Grid
open RealBox
variable {m : ℕ} {d A V : ℝ}

lemma bell_abs_even {n : ℕ} (hn : Even n) (x : ℝ) :
    x^n ≤ (n.factorial:ℝ) * bellTest x := by
  have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg _) n
  rw [hn.pow_abs] at h
  have he : Real.exp |x| ≤ bellTest x := by
    unfold bellTest
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp (h.trans he)

def twelfthPrice (V : ℝ) := ((22:ℕ).factorial:ℝ)*(2*Real.exp (V/2))

lemma twelfthPrice_pos (V : ℝ) : 0 < twelfthPrice V := by unfold twelfthPrice; positivity

lemma stable_sum (x y : ℝ) : (x+y)^12 ≤ 40^11*x^12 + 3/2*y^12 := by
  have h : Even 12 := by decide
  have hg := (h.convexOn_pow (𝕜:=ℝ)).2 (Set.mem_univ (40*x))
    (Set.mem_univ (40/39*y)) (by norm_num : (0:ℝ) ≤ 1/40)
    (by norm_num : (0:ℝ) ≤ 39/40) (by norm_num)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show 1/40*(40*x)+39/40*(40/39*y) = x+y by ring] at hg
  refine hg.trans ?_
  simp only [mul_pow]
  linarith only [show 0 ≤ y^12 by positivity]

lemma free_twelfth (p : Site m) (hd : 0 < d) (ha : 0 ≤ A)
    (u : Heights m) (hu : ∑ i, u i = 0) (hV : 0 ≤ V)
    (hp : ∀ x, (fieldSum u x)^2 ≤ V*(anchor p d).q x)
    {C η : ℝ} (hη : 0 < η)
    (hc : (∫ x,(fieldSum u x)^2 ∂freeLaw p d A) ≤ C*η^2) :
    Integrable (fun x => (fieldSum u x)^12) (freeLaw p d A) ∧
    (∫ x,(fieldSum u x)^12 ∂freeLaw p d A) ≤ (C+twelfthPrice V)*η := by
  have hi : Integrable (fun x => (fieldSum u x)^2) (freeLaw p d A) := by
    simpa only [fieldSum,mul_comm] using freeLaw_integrable p hd A u hu
  obtain ⟨hm,hb⟩ := free_mgf p hd ha u hu hV hp
  have hv : Integrable (fun x => (fieldSum u x)^12) (freeLaw p d A) := by
    refine (hm.const_mul ((12:ℕ).factorial:ℝ)).mono'
      (show Continuous (fun x => (fieldSum u x)^12) by unfold fieldSum;fun_prop).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact bell_abs_even (by decide) _
  refine ⟨hv,?_⟩
  apply (integral_mono hv ((hi.div_const η).add (hm.const_mul (η*((22:ℕ).factorial:ℝ))))
    (fun x => ?_)).trans
  · simp only [Pi.add_apply]
    rw [integral_add (hi.div_const η) (hm.const_mul _),integral_div,integral_const_mul]
    refine (add_le_add (div_le_div_of_nonneg_right hc hη.le)
      (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ η*((22:ℕ).factorial:ℝ)))).trans_eq ?_
    unfold twelfthPrice
    field_simp
  · have he : (fieldSum u x)^12 ≤ (fieldSum u x)^2 / η + η*(fieldSum u x)^22 := by
      generalize fieldSum u x = a
      field_simp
      nlinarith only [sq_nonneg (a-η*a^11),sq_nonneg a,sq_nonneg (η*a^11)]
    refine he.trans (add_le_add le_rfl ?_)
    dsimp
    rw [mul_assoc η]
    exact mul_le_mul_of_nonneg_left (bell_abs_even (by decide) _) hη.le

def Moment12 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (C : ℝ) : Prop :=
  Integrable (fun x => X x ^ 12) μ ∧ (∫ x,X x ^ 12 ∂μ) ≤ C

lemma Moment12.add {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X Y Z : Ω → ℝ}
    {C D E : ℝ} (h : Moment12 μ X C) (g : Moment12 μ Y D)
    (me : Measurable Z) (e : ∀ x,Z x = X x + Y x) (hd : 40^11*C+3/2*D ≤ E) :
    Moment12 μ Z E := by
  have hi := (h.1.const_mul ((40:ℝ)^11)).add (g.1.const_mul ((3:ℝ)/2))
  have hp (x : Ω) : Z x ^ 12 ≤ 40^11*X x ^ 12 + 3/2*Y x ^ 12 := by
    rw [e]
    exact stable_sum _ _
  have hz : Integrable (fun x => Z x ^ 12) μ := by
    refine hi.mono' (me.pow_const 12).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hp x
  refine ⟨hz,(integral_mono hz hi hp).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (h.1.const_mul _) (g.1.const_mul _),integral_const_mul,integral_const_mul]
  exact le_trans (by gcongr; exact h.2; exact g.2) hd

end Debye.Grid
