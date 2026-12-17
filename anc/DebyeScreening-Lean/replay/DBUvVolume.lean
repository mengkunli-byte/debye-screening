import DBUvUniform
import DBLawUnique

/-! # Passing the fixed-box UV estimate to the thermodynamic filter
Uniformity in the number of marks is explicit: the smaller Dirichlet
vessel may depend on the support but not on the moment order. -/
open Filter Topology MeasureTheory Real Finset
noncomputable section
namespace Debye

lemma FiniteLaw.hasExp {d z Z : ℝ} {b : Wall} {q : Square} {μ : Law}
    (h : FiniteLaw d z b q μ Z) (hd : 0 < d) (hd1 : d < 1) : HasVertexExp μ := by
  obtain ⟨ρ,hρ,_,_,rfl⟩ := h.raw
  have := hρ.normalized.2
  refine HasVertexExp.tilt ?_ _ _
  obtain ⟨Ω,m,v,X,V,hg,hv,_,_,rfl⟩ := hρ
  have h0 : logTilt q 0 V = 0 := by ext; simp [logTilt]
  have := hg.1
  rw [h0,tilted_zero]
  exact hg.raw_exp hv hd hd1

namespace Marks

def EvenOrder (ν : Wall → Square → Law) : Prop :=
  ∀ w, Positive w → ∃ D : Square, ∀ᶠ q in Square.exhaust, ∀ b k,
    mean (Onsager.diagonalSign k) (fun _ => w) (ν b q) ≤
      mean (Onsager.diagonalSign k) (fun _ => w) (ν .D D)

def term (w : Weight) (t : ℝ) (n : ℕ) (a : Sample) : ℝ :=
  (t*‖a.2 w‖)^(2*n) / ((2*n).factorial:ℝ)

lemma term_nn (w : Weight) {t : ℝ} (ht : 0 < t) (n : ℕ) (a : Sample) :
    0 ≤ term w t n a := by unfold term; positivity

lemma term_le (w : Weight) {t : ℝ} (ht : 0 < t) (n : ℕ) (a : Sample) :
    term w t n a ≤ (1/2:ℝ)^(2*n) * exp (2*t*‖a.2 w‖) := by
  have hh := mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp (2*t*‖a.2 w‖) (by positivity) (2*n))
    (by positivity : 0 ≤ (1/2:ℝ)^(2*n))
  rw [← mul_div_assoc, ← mul_pow,show ((1:ℝ)/2)*(2*t*‖a.2 w‖) = t*‖a.2 w‖ by ring] at hh
  exact hh

variable {μ : Law} {t : ℝ}
lemma term_int (h : HasVertexExp μ) (w : Weight) (ht : 0 < t) (n : ℕ) :
    Integrable (term w t n) μ :=
  ((h w (2*t) (by positivity)).const_mul ((1/2:ℝ)^(2*n))).mono'
    (by unfold term; exact ((((measurable_const.mul (absoluteMark_meas w)).pow_const
      (2*n)).div_const _).aestronglyMeasurable))
    (ae_of_all _ (fun a => by rw [Real.norm_eq_abs,abs_of_nonneg (term_nn _ ht _ _)]; exact term_le w ht n a))

lemma cosh_sum (h : HasVertexExp μ) (w : Weight) (ht : 0 < t) :
    HasSum (fun n => (t^(2*n)*
      mean (Onsager.diagonalSign n) (fun _ => w) μ) / ((2*n).factorial:ℝ))
      (∫ a, cosh (t*‖a.2 w‖) ∂μ) := by
  have hs := ((summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1:ℝ)/2 < 1 by norm_num)).mul_right (∫ a, exp (2*t*‖a.2 w‖) ∂μ)).comp_injective
        (i:=fun n : ℕ => 2*n) (fun a b h => by dsimp at h; omega)
  have hn : Summable (fun n => ∫ a, ‖term w t n a‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun a => norm_nonneg _) _ hs
    intro n
    simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (term_nn w ht _ _)]
    rw [← integral_const_mul]
    exact integral_mono (term_int h w ht n) ((h w (2*t) (by positivity)).const_mul _)
      (term_le w ht n)
  have he := integral_tsum_of_summable_integral_norm (term_int h w ht) hn
  have hc (x : Sample) : ∑' n, term w t n x = cosh (t*‖x.2 w‖) :=
    (Real.hasSum_cosh _).tsum_eq
  have hm (n : ℕ) : (∫ a, term w t n a ∂μ) =
      (t^(2*n)*mean (Onsager.diagonalSign n) (fun _ => w) μ) / ((2*n).factorial:ℝ) := by
    simp only [term,mul_pow,integral_div,integral_const_mul,mean,obs,Onsager.diagonal,Complex.ofReal_re]
  simp_rw [hc] at he
  simp only [Real.norm_eq_abs,abs_of_nonneg (term_nn w ht _ _)] at hn
  rw [← he]
  simp_rw [hm] at hn ⊢
  exact hn.hasSum

variable {ν : Wall → Square → Law} {d z : ℝ} {Z : Wall → Square → ℝ}

lemma cosh_int (h : HasVertexExp μ) (w : Weight) (ht : 0 < t) :
    Integrable (fun a : Sample => cosh (t*‖a.2 w‖)) μ := by
  have hh : Measurable (fun a : Sample => cosh (t*‖a.2 w‖)) :=
    Real.continuous_cosh.measurable.comp (measurable_const.mul (absoluteMark_meas w))
  refine (h w t ht).mono' hh.aestronglyMeasurable (ae_of_all _ (fun a => ?_))
  rw [Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _),Real.cosh_eq]
  have hp := Real.exp_le_exp.mpr (neg_le_self (show 0 ≤ t*‖a.2 w‖ by positivity))
  linarith

lemma EvenOrder.positive_exp (h : EvenOrder ν)
    (hv : ∀ b q, HasVertexExp (ν b q)) {w : Weight} (hw : Positive w)
    (b : Wall) (ht : 0 < t) :
    ExpMark.Budget (ν b) Square.exhaust (fun a => exp (t*‖a.2 w‖)) := by
  obtain ⟨D,hD⟩ := h w hw
  refine ⟨2*∫ a, cosh (t*‖a.2 w‖) ∂ν .D D,?_⟩
  filter_upwards [hD] with Q hq
  have hh : (∫ a, cosh (t*‖a.2 w‖) ∂ν b Q) ≤ (∫ a, cosh (t*‖a.2 w‖) ∂ν .D D) := by
    have h₁ := cosh_sum (hv b Q) w ht
    have h₂ := cosh_sum (hv .D D) w ht
    rw [← h₁.tsum_eq,← h₂.tsum_eq]
    exact h₁.summable.tsum_le_tsum (fun n => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hq b n) (by positivity)) (by positivity)) h₂.summable
  refine ⟨hv b Q w t ht,le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))⟩
  rw [← integral_const_mul]
  apply integral_mono (hv _ _ _ _ ht) ((cosh_int (hv _ _) w ht).const_mul _)
  intro a
  dsimp only
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-(t*‖a.2 w‖))]

lemma parts_dom {a : Sample} {w : Weight}
    (hw : a.2 w = ∑ i : Tag, coeff i * a.2 (part i w)) (ht : 0 < t) :
    exp (t*‖a.2 w‖) ≤ ∑ i : Tag, exp (4*t*‖a.2 (part i w)‖) := by
  obtain ⟨j,hj,hm⟩ := exists_max_image univ
    (fun i : Tag => ‖a.2 (part i w)‖) univ_nonempty
  apply le_trans _ (single_le_sum (f:=fun i => exp (4*t*‖a.2 (part i w)‖))
    (fun _ _ => (exp_pos _).le) hj)
  rw [exp_le_exp,hw,mul_comm 4,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht.le
  refine (norm_sum_le _ _).trans ?_
  have hp (i : Tag) (_ : i ∈ univ) : ‖coeff i * a.2 (part i w)‖ ≤ ‖a.2 (part j w)‖ := by
    have hc : ‖coeff i‖ = 1 := by unfold coeff; split_ifs <;> simp
    rw [norm_mul,hc,one_mul]
    exact hm i (mem_univ _)
  simpa [Tag] using sum_le_sum hp

theorem EvenOrder.uniform (h : EvenOrder ν)
    (hf : ∀ b q, FiniteLaw d z b q (ν b q) (Z b q)) (hd : 0 < d) (hd1 : d < 1)
    (b : Wall) : UniformVertexExp (ν b) Square.exhaust := by
  have hv := fun b q => (hf b q).hasExp hd hd1
  intro w t ht
  let F (i : Tag) (a : Sample) := exp (4*t*‖a.2 (part i w)‖)
  have hg (i : Tag) : ∃ C, ∀ᶠ q in Square.exhaust,
      Integrable (F i) (ν b q) ∧ (∫ a, F i a ∂ν b q) ≤ C :=
    h.positive_exp hv (part_positive i w) b (by positivity)
  choose C hC using hg
  refine ⟨∑ i, C i,?_⟩
  filter_upwards [eventually_all.mpr hC] with q hq
  have hj (i : Tag) (_ : i ∈ univ) := (hq i).1
  refine ⟨hv b q w t ht,le_trans
    (integral_mono_ae (hv b q w t ht) (integrable_finsetSum _ hj) ?_) ?_⟩
  · exact (finite_linear (hf b q) w).mono (fun a hh => parts_dom hh ht)
  · rw [integral_finsetSum _ hj]
    exact sum_le_sum fun i _ => (hq i).2

end Marks
end Debye
