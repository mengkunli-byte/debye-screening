import DBAngleSymbol
import DBGridMix
import DBRatioDisplace

open MeasureTheory Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace Debye.Angular
open Grid
variable {ι Ω : Type*} [Fintype ι]

def coeff (a b : ℝ) (x y : Bool) := (a+b)/4 + (b-a)/4 * (charge x * charge y)

lemma coeff_psd (a b : ℝ) (ha : |a| ≤ b) (p : Ω → Bool) :
    KernelPSD (fun x y => coeff a b (p x) (p y)) := by
  have h₁ := KernelPSD.one (Ω:=Ω) |>.scale (show 0 ≤ (a+b)/4 from by linarith [neg_le_abs a])
  have h₂ := (KernelPSD.one.diag (fun x => charge (p x))).scale
    (show 0 ≤ (b-a)/4 from by linarith [le_abs_self a])
  simpa only [coeff,mul_one,one_mul] using h₁.add h₂

lemma coeff_sym (a b : ℝ) (x y : Bool) : coeff a b x y = coeff a b y x := by
  unfold coeff
  rw [mul_comm (charge x)]

def multiplier (a b : ι → ℝ) (x y : Sign ι) := ∏ i, coeff (a i) (b i) (x i) (y i)

lemma mult_sym (a b : ι → ℝ) (x y : Sign ι) : multiplier a b x y = multiplier a b y x :=
  prod_congr rfl fun _ _ => coeff_sym _ _ _ _

lemma mult_psd (a b : ι → ℝ) (h : ∀ i, |a i| ≤ b i) : KernelPSD (multiplier a b) := by
  classical
  unfold multiplier
  generalize (univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => simp only [prod_empty]; exact KernelPSD.one
  | @insert i t hi ih =>
    simp only [prod_insert hi]
    exact (coeff_psd _ _ (h i) (fun x : Sign ι => x i)).mul ih
      (fun _ _ => coeff_sym _ _ _ _) (fun _ _ => prod_congr rfl fun _ _ => coeff_sym _ _ _ _)

lemma pair_cos (x : ℝ) : (↑(2*Real.cos x):ℂ) = phase x + phase (-x) := by
  rw [show phase (-x) = conj (phase x) from by simp [phase, ← Complex.exp_conj],
    Complex.add_conj,phase,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re]

lemma pair_factor (a b u v : ℝ) :
    (↑(a*Real.cos u + b*Real.cos v):ℂ) =
    ∑ x,∑ y,(coeff a b x y : ℂ) * phase ((minus x y:ℝ)*u) * phase ((plus x y:ℝ)*v) := by
  rw [show a*Real.cos u + b*Real.cos v = a/2*(2*Real.cos u) + b/2*(2*Real.cos v) by ring,
    Complex.ofReal_add,Complex.ofReal_mul (a/2),Complex.ofReal_mul (b/2),pair_cos,pair_cos]
  norm_num [Fintype.sum_bool, coeff,minus,plus,charge,sgn]
  ring

def wave (u : ι → ℝ) (a : ι → ℤ) := phase (∑ i,(a i : ℝ)*u i)

lemma pair_product (a b u v : ι → ℝ) :
    (↑(∏ i, (a i*Real.cos (u i) + b i*Real.cos (v i))):ℂ) =
      ∑ x : Sign ι, ∑ y : Sign ι, (multiplier a b x y : ℂ) *
        wave u (diff x y) * wave v (together x y) := by
  classical
  simp only [Complex.ofReal_prod, pair_factor, Fintype.prod_sum,wave,multiplier,
    phase_sum, diff,together, prod_mul_distrib]

lemma sym_fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (q : ι → ℤ) (x y : Sign ι) :
    fourier v q (diff x y) = fourier v q (diff y x) := by
  have h := sector_diff q x y
  have h' := sector_diff q y x
  rw [fourier,fourier,lift_diff,lift_diff, norm_smul,norm_smul,norm_sub_rev]
  simp only [show (∑ i,diff x y i * q i) = 0 ↔ (∑ i,diff y x i * q i) = 0 by omega]

omit [Fintype ι] in
lemma together_swap (x y : Sign ι) : together x y = together y x := by
  funext i
  unfold together
  have ha := plus_add (x i) (y i)
  have hb := plus_add (y i) (x i)
  omega

theorem pair_positive {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {v : ι → E} {w : ι → F} {q p : ι → ℤ}
    (h : Majorizes v w q) (hp : p = q ∨ p = 0) (a b : ι → ℝ) (hab : ∀ i, |a i| ≤ b i) :
    0 ≤ ∑ x : Sign ι,∑ y : Sign ι, multiplier a b x y *
      (fourier v q (diff x y) * fourier w p (together x y)) := by
  let hk := (mult_psd a b hab).mul (fourier_product h hp) (mult_sym a b)
    (fun x y => by rw [sym_fourier,together_swap])
  simpa only [one_mul] using hk.all (fun x => x) (fun _ => 1)
end Debye.Angular
