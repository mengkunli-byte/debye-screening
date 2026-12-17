import DBRatioScore
import DBOnUniform

/-! Site profiles under the Dirichlet Gaussian, with arbitrary
complex coefficients rather than only the original cell integrals. -/
open MeasureTheory Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Debye.Grid
open Onsager
variable {n k : ℕ} {d bK a A C H L u : ℝ}
  {B p : Site n → ℝ} {K : Site n → Site n → ℝ} {o : Plane}
  {ρ : Measure (Heights n)} [IsProbabilityMeasure ρ]

def wave (b : Site n → ℂ) (x : Heights n) : ℂ := ∑ i, b i * phase (x i)

lemma wave_cont (b : Site n → ℂ) : Continuous (wave b) := by
  unfold wave phase
  fun_prop

lemma wave_bound (b : Site n → ℂ) (x : Heights n) : ‖wave b x‖ ≤ ∑ i, ‖b i‖ := by
  apply (norm_sum_le _ _).trans
  simp [phase_norm]

lemma wave_int (b : Site n → ℂ) (k : ℕ) :
    Integrable (fun x => ‖wave b x‖^k) ρ := by
  refine (integrable_const ((∑ i,‖b i‖)^k)).mono'
    ((wave_cont b).norm.pow _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (wave_bound b x) k

lemma wave_expand (b : Site n → ℂ) (s : Fin k → Bool) (x : Heights n) :
    (∏ r,signed (wave b x) (s r)) =
      ∑ j : Fin k → Site n,(∏ r,signed (b (j r)) (s r)) *
        phase (∑ i,arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s j i * x i) := by
  simp only [wave,signed_sum,signed_mul,signed_phase]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro j _
  rw [prod_mul_distrib,source_read]
  simp only [univ_eq_empty,sum_empty,zero_add,phase_sum]

lemma wave_identity (b : Site n → ℂ) (k : ℕ) (a : ℝ) (o : Plane) :
    (∫ x, ‖wave b x‖^(2*k) ∂ρ) =
      ‖∑ j : Fin (k+k) → Site n,(∏ r,signed (b (j r)) (diagonalSign k r)) *
        charArray ρ (arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 (diagonalSign k) j)‖ := by
  have h (x : Heights n) : ((‖wave b x‖^(2*k):ℝ):ℂ) =
      ∏ r,signed (wave b x) (diagonalSign k r) := by
    simp only [diagonalSign,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
      signed, ↓reduceIte,Bool.false_eq_true,Complex.star_def,prod_const,card_univ,Fintype.card_fin]
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,pow_mul,
      Complex.ofReal_pow,Complex.ofReal_pow]
  have hi (v : Heights n) : Integrable (fun x : Heights n => phase (∑ i, v i * x i)) ρ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun x => (phase_norm _).le)
    apply Continuous.aestronglyMeasurable
    unfold phase
    fun_prop
  have e : (∫ x, ‖wave b x‖^(2*k) ∂ρ) =
      ‖∫ x, ((‖wave b x‖^(2*k):ℝ):ℂ) ∂ρ‖ := by
    rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    exact integral_nonneg fun _ => by positivity
  rw [e]
  simp_rw [h,wave_expand (o:=o) (a:=a)]
  rw [integral_finsetSum _ (fun j _ => (hi _).const_mul _)]
  simp only [charArray,integral_const_mul]

lemma wave_moment (_ha : 0 < a) (h : Rows p B K C)
    (hb : BareMajorant ρ o a d bK B K H u)
    (b : Site n → ℂ) (W : Site n → ℝ) (hw : ∀ i,0 ≤ W i)
    (hle : ∀ i,‖b i‖ ≤ amplitude d bK a * (W i * p i)) (k : ℕ) :
    (∫ x, ‖wave b x‖^(2*k) ∂ρ) ≤
      H^(k+k) * ∑ j : Fin (k+k) → Site n,
        (∏ r,W (j r)*p (j r)) * (majorant B K j)^u := by
  rw [wave_identity b k a o,mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul,norm_prod]
  have hl (r : Fin (k+k)) (_ : r ∈ univ) :
      ‖signed (b (j r)) (diagonalSign k r)‖ ≤ amplitude d bK a * (W (j r) * p (j r)) := by
    cases diagonalSign k r <;> simpa [signed] using hle (j r)
  apply (mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => norm_nonneg _) hl)
    (norm_nonneg _)).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_comm (amplitude _ _ _ ^ _),
    mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hb _ j)
    (prod_nonneg (fun _ _ => mul_nonneg (hw _) (h.nn _)))).trans_eq (by ring)

theorem wave_plain (ha : 0 < a) (h : Rows p B K C) (hl : 0 ≤ L)
    (hh : 0 ≤ H) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hb : BareMajorant ρ o a d bK B K H u)
    (b : Site n → ℂ) (hle : ∀ i,‖b i‖ ≤ amplitude d bK a * (L * p i)) (k : ℕ) :
    (∫ x, ‖wave b x‖^(2*k) ∂ρ) ≤ coeff (L*H*(C+1)^u) u (2*k) := by
  apply (wave_moment ha h hb b (fun _ => L) (fun _ => hl) hle k).trans
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc,←mul_sum]
  have hv := h.plain_bound (I:=Fin (k+k)) hu hu1
  rw [Fintype.card_fin] at hv
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (pow_nonneg hl _)) (pow_nonneg hh _)).trans
  rw [two_mul]
  simp only [coeff,mul_pow]
  exact le_of_eq (by ring)

end Debye.Grid
