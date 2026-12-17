import DBOnBound
import DBOnSeries
import DBTiltBridge

/-! # Mesh moment bound from a bare characteristic majorization

The estimate is at fixed physical volume, for arbitrary cell-integrated
weights. The hypotheses do not involve moments or Gibbs normalizers. -/
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Debye
namespace Onsager

theorem rpow_pow {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (a : ℝ) :
    (u^n)^a = (u^a)^n := by
  rw [← Real.rpow_natCast_mul hu,mul_comm (n:ℝ) a,Real.rpow_mul_natCast hu]

theorem Rows.plain_bound {I X : Type*} [DecidableEq I] [Fintype I] [Fintype X]
    {p B : X → ℝ} {K : X → X → ℝ} {C u : ℝ}
    (h : Rows p B K C) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    ∑ j : I → X, (∏ i, p (j i)) * (majorant B K j)^u ≤
      coeff ((C+1)^u) u (Fintype.card I) := by
  have ht := (h.plain (I := I)).root hu hu1
  have hc := h.Cnn
  rw [prod_const,card_univ,Real.mul_rpow (by positivity) (by positivity),rpow_pow
    (show 0 ≤ C+1 by positivity),mul_comm] at ht
  exact ht

def diagonalSign (k : ℕ) : Fin (k+k) → Bool :=
  Fin.append (fun _ : Fin k => true) (fun _ : Fin k => false)

lemma diagonal (k : ℕ) (w : Weight) (a : Sample) :
    vertexProd (diagonalSign k) (fun _ => w) a = ((‖a.2 w‖^(2*k):ℝ):ℂ) := by
  simp only [vertexProd,diagonalSign,Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    signed, ↓reduceIte,Bool.false_eq_true,Complex.star_def,prod_const,card_univ,Fintype.card_fin]
  rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,pow_mul,Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_pow]

lemma moment_identity (μ : Law) (k : ℕ) (w : Weight) :
    ‖Grid.charMixed μ (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 (diagonalSign k) (fun _ => w)‖ =
      ∫ x, ‖x.2 w‖^(2*k) ∂μ := by
  simp only [Grid.charMixed, Grid.probeMix,univ_eq_empty,sum_empty,Grid.phase_zero,one_mul,diagonal]
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact integral_nonneg fun _ => by positivity

end Onsager

namespace Grid
open Onsager
variable {n k : ℕ} {d bK a A C H L u : ℝ}
  {B p : Site n → ℝ} {K : Site n → Site n → ℝ} {o : Plane}
  {ρ : Measure (Heights n)} [IsProbabilityMeasure ρ]

theorem leg_le (ha : 0 < a) (s : Bool) {w : Weight}
    (hl : ∀ y, ‖w y‖ ≤ L) (i : Site n) :
    ‖leg o a d bK s w i‖ ≤ amplitude d bK a * (L * a^2) := by
  have hm := norm_setIntegral_le_of_norm_le_const (f := w.toFun) (cell_finite o a i)
    (fun y _ => hl y)
  rw [cell_area o ha.le i] at hm
  have hp : 0 ≤ amplitude d bK a := by unfold amplitude; positivity
  rw [leg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_left _ hp
  cases s <;> simpa [signed] using hm

theorem smearing_le (_h : Rows p B K C) (ha : 0 < a)
    (hA : ∀ i, a^2 ≤ A * p i) (s : Fin k → Bool) {w : Fin k → Weight}
    (hL : ∀ i y, ‖w i y‖ ≤ L) (j : Fin k → Site n) :
    ‖smearing o a d bK s w j‖ ≤ (L*A)^k * (∏ i, p (j i)) * amplitude d bK a ^ k := by
  have hp : 0 ≤ amplitude d bK a := by unfold amplitude; positivity
  rw [smearing,norm_prod]
  have hq (i : Fin k) (_ : i ∈ univ) :
      ‖leg o a d bK (s i) (w i) (j i)‖ ≤ L*A * p (j i) * amplitude d bK a := by
    apply (leg_le ha _ (hL i) _).trans
    have hL₀ := (norm_nonneg _).trans (hL i 0)
    simpa only [mul_assoc, mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA (j i)) hL₀) hp
  simpa only [mul_pow,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (fun _ _ => norm_nonneg _) hq

/-- Point-source estimate: all ultraviolet and boundary information
is expressed by the two one-variable functions and their row costs. -/
def BareMajorant (ρ : Measure (Heights n)) (o : Plane) (a d bK : ℝ)
    (B : Site n → ℝ) (K : Site n → Site n → ℝ) (H u : ℝ) : Prop :=
  ∀ {k : ℕ} (s : Fin k → Bool) (j : Fin k → Site n),
    amplitude d bK a ^ k *
      ‖charArray ρ (arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s j)‖ ≤
      H^k * (majorant B K j)^u

lemma charMixed_le (h : Rows p B K C) (ha : 0 < a) (hA : ∀ i, a^2 ≤ A * p i)
    (hl : 0 ≤ L) (hlA : 0 ≤ A) (hh : 0 ≤ H) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hb : BareMajorant ρ o a d bK B K H u)
    (s : Fin k → Bool) {w : Fin k → Weight} (hL : ∀ i y, ‖w i y‖ ≤ L) :
    ‖charMixed (ρ.map (sample o a d bK)) (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s w‖ ≤
      coeff (L*A*H*(C+1)^u) u k := by
  rw [charMixed_grid]
  apply (norm_sum_le _ _).trans
  have hg (j : Fin k → Site n) (_ : j ∈ univ) :
      ‖smearing o a d bK s w j * charArray ρ (arraySource o a (Fin.elim0 : Fin 0 → ℝ)
        Fin.elim0 s j)‖ ≤ (L*A*H)^k * ((∏ i, p (j i)) * (majorant B K j)^u) := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right
      (smearing_le h ha hA s hL j) (norm_nonneg _)).trans
    rw [mul_assoc _ (amplitude d bK a ^ k)]
    apply (mul_le_mul_of_nonneg_left (hb s j) (mul_nonneg (by positivity)
      (prod_nonneg fun i _ => h.nn _))).trans
    rw [mul_pow (L*A)]
    apply le_of_eq; ring
  refine (sum_le_sum hg).trans ?_
  rw [← mul_sum]
  have ht := h.plain_bound (I := Fin k) hu hu1
  rw [Fintype.card_fin] at ht
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (L*A*H)^k)).trans
  simp only [coeff,mul_pow]
  apply le_of_eq; ring

theorem moments_bound (h : Rows p B K C) (ha : 0 < a) (hA : ∀ i, a^2 ≤ A * p i)
    (hl : 0 ≤ L) (hlA : 0 ≤ A) (hh : 0 ≤ H) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hb : BareMajorant ρ o a d bK B K H u)
    (w : Weight) (hL : ∀ y, ‖w y‖ ≤ L) :
    Moments (ρ.map (sample o a d bK)) w (L*A*H*(C+1)^u) u := by
  intro k
  have ht := charMixed_le h ha hA hl hlA hh hu hu1 hb (diagonalSign k)
      (w := fun _ => w) (fun _ => hL)
  rw [moment_identity,← two_mul k] at ht
  refine ⟨?_,ht⟩
  have hv := exp_at_mesh n (ρ:=ρ) o a d bK
  have hh := hv.moment (diagonalSign k) (fun _ => w)
  rw [show vertexProd (diagonalSign k) (fun _ => w) =
    (fun x : Sample => ((‖x.2 w‖^(2*k):ℝ):ℂ)) from funext (diagonal k w)] at hh
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hh.norm

end Grid
end Debye
