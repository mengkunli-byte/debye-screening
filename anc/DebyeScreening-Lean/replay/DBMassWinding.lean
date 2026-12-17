import DBMassFold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The quadratic contribution of the lifted zero mode beyond a single
period is exponentially suppressed, uniformly in the number of sites. -/
noncomputable section
open Real Finset MeasureTheory
namespace Debye.Mass
open Cross Grid
variable {n : ℕ} {d a t : ℝ}

def tax (k : ℤ) := pulse (1/(16*π^2)) 0 k
def charge := ∑' k,tax k

lemma tax_eq (k : ℤ) : tax k = exp (-((k:ℝ)^2)/8) := by
  unfold tax pulse
  congr 1
  field_simp
  ring

lemma taxes : Summable tax := pulse_sum (by positivity) _
lemma tax_pos (k : ℤ) : 0 < tax k := exp_pos _
lemma charge_pos : 0 < charge :=
  (tax_pos 0).trans_le (taxes.le_tsum 0 (fun k _ => (tax_pos k).le))

lemma principal_cos (x : ℝ) :
    (Cross.principal (π/4) x)^2 ≤ π^2/2 * (1-cos x) := by
  have he : cos (Cross.principal (π/4) x) = cos x := by
    rw [Cross.principal,show ∀ (k : ℤ),8*(π/4)*(k:ℝ) = (k:ℝ)*(2*π)
      from fun _ => by ring,cos_sub_int_mul_two_pi]
  have hh := cos_le_one_sub_mul_cos_sq (reduced x)
  rw [he] at hh
  have hp : 2/π^2 * (Cross.principal (π/4) x)^2 ≤ 1 - cos x := by linarith only [hh]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ π^2/2))
  apply le_of_eq;field_simp

lemma tax_tail {u x : ℝ} (hu : 1 ≤ u) (h : 2*(Cross.principal (π/4) x)^2 < x^2) :
    x^2 * pulse u x 0 ≤ 8 * exp (-u/4) * tax (-wind (π/4) x) *
      pulse u x (-wind (π/4) x) := by
  let y := Cross.principal (π/4) x
  let k := -wind (π/4) x
  have hxy : x+2*π*k = y := by unfold k y Cross.principal;rw [Int.cast_neg];ring
  have hk : (1:ℝ) ≤ (k:ℝ)^2 := by
    by_cases he : k = 0
    · rw [he,Int.cast_zero,mul_zero,add_zero] at hxy
      exact (by change 2*y^2 < x^2 at h;rw [hxy] at h;nlinarith)
    have ha : (1:ℤ) ≤ k^2 := by
      rcases lt_or_gt_of_ne he with hn|hn
      · have hh : k ≤ -1 := by omega
        nlinarith
      have hh : 1 ≤ k := by omega
      nlinarith
    exact_mod_cast ha
  have hx : 4*(k:ℝ)^2 ≤ x^2 := by
    have hp : 16 * (k:ℝ)^2 ≤ (2*π*k)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [two_le_pi]) (sq_nonneg _)
    rw [show 2*π*k = y-x by linarith] at hp
    change 2*y^2 < x^2 at h
    nlinarith [sq_nonneg (y+x)]
  have ha : x^2 / 8 ≤ -u/4 + -(k:ℝ)^2/8 + (-u/2)*y^2 + (u/2)*x^2 := by
    change 2*y^2 < x^2 at h
    nlinarith [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ x^2/2 - y^2/2 - 1/4 by linarith)]
  change x^2 * pulse u x 0 ≤ 8 * exp (-u/4) * tax k * pulse u x k
  rw [tax_eq,pulse,pulse,Int.cast_zero,mul_zero,add_zero,hxy,
    mul_assoc 8,mul_assoc 8,← exp_add,← exp_add,← le_div_iff₀ (exp_pos _),mul_div_assoc,
    ← exp_sub]
  linarith [add_one_le_exp (-u/4 + -(k:ℝ)^2/8 + -u/2*y^2 - -u/2*x^2)]

lemma weight_tax [NeZero n] (d a : ℝ) (hu : 1 ≤ t*(n:ℝ)^2) (x : Heights n) :
    ∃ k : ℤ, (box n d a t .N).weight x * (averageH x)^2 ≤
      π^2 * ((box n d a t .N).weight x * (1-cos (averageH x))) +
      8 * exp (-(t*n^2)/4) * (tax k * (box n d a t .N).weight (x+step k)) := by
  let B := box n d a t .N
  by_cases he : (averageH x)^2 ≤ π^2 * (1-cos (averageH x))
  · refine ⟨0,(mul_le_mul_of_nonneg_left he (B.weight_pos _).le).trans ?_⟩
    rw [mul_left_comm]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg (tax_pos _).le (B.weight_pos _).le))
  have hh := lt_of_not_ge he
  let k := -wind (π/4) (averageH x)
  refine ⟨k, le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (mul_nonneg
    (B.weight_pos _).le (sub_nonneg.mpr (cos_le_one _)))) ?_⟩
  have hz : (step 0 : Heights n) = 0 := by ext i;simp [step]
  have he' := weight_step d a t x 0
  rw [hz,add_zero] at he'
  rw [he',weight_step]
  have h := tax_tail hu (by linarith only [hh, principal_cos (averageH x)] :
      2*Cross.principal (π/4) (averageH x)^2 < (averageH x)^2)
  convert mul_le_mul_of_nonneg_left h (mul_nonneg
    ((box n d a 0 .N).weight_pos x).le (exp_pos (-t/2*V x)).le) using 1 <;> (try unfold k) <;> ring

def deposit (B : RealBox (Site n)) (x : Heights n) :=
  ∑' k : ℤ,tax k * B.weight (x+step k)

lemma deposit_tax [NeZero n] (d a : ℝ) (ht : 0 < t) (x : Heights n) (k : ℤ) :
    tax k * (box n d a t .N).weight (x+step k) ≤ deposit (box n d a t .N) x := by
  let B := box n d a t .N
  let C := (box n d a 0 .N).weight x * exp (-t/2 * V x)
  have hh : Summable (fun k => tax k * B.weight (x+step k)) := by
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (tax_pos i).le (B.weight_pos _).le)
      _ (taxes.mul_right C)
    intro i
    rw [show B = box n d a t .N from rfl,weight_step]
    apply mul_le_mul_of_nonneg_left _ (tax_pos _).le
    exact mul_le_of_le_one_right (mul_nonneg ((box n d a 0 .N).weight_pos x).le (exp_pos _).le)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by
        have := mul_nonneg ht.le (sq_nonneg (n:ℝ));linarith) (sq_nonneg _)))
  exact hh.le_tsum k (fun i _ => mul_nonneg (tax_pos i).le (B.weight_pos _).le)

lemma deposit_int (B : RealBox (Site n)) (hg : B.Grounded) :
    Integrable (deposit B) ∧ (∫ x,deposit B x) = charge*B.Z := by
  have hi (k : ℤ) : Integrable (fun x => tax k * B.weight (x+step k)) :=
    ((measurePreserving_add_right volume (step k)).integrable_comp_of_integrable (B.weight_int hg)).const_mul _
  have he (k : ℤ) : (∫x,tax k * B.weight (x+step k)) = tax k * B.Z := by
    rw [integral_const_mul,integral_add_right_eq_self]; rfl
  have hh : (∫ x,deposit B x) = charge*B.Z := by
    apply Pins.Winding.series_integral (F:=fun k x => tax k * B.weight (x+step k))
      (fun i _ => mul_nonneg (tax_pos i).le (B.weight_pos _).le)
      hi _ ?_
    swap
    · simp_rw [he]
      exact taxes.hasSum.mul_right _
    intro x
    have hq (v : Heights n) : 0 ≤ B.q v :=
      add_nonneg (sum_nonneg fun i _ => mul_nonneg (hg.2.1 _) (sq_nonneg _))
        (sum_nonneg fun e _ => mul_nonneg hg.1.le (sq_nonneg _))
    apply Summable.hasSum
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (tax_pos i).le (B.weight_pos _).le)
      _ (taxes.mul_right (exp B.budget))
    intro i
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ((sub_le_self _ (div_nonneg (hq _) (by norm_num : (0:ℝ) ≤ 2))).trans
        (B.phaseSum_le _))) (tax_pos _).le
  refine ⟨?_,hh⟩
  by_contra hn
  exact (mul_pos charge_pos (B.Z_pos hg)).ne' (hh.symm.trans (integral_undef hn))

end Debye.Mass
