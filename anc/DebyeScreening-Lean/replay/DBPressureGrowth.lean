import DBPressureSurface
/-! On a discrete ray, a persistent discrepancy would force a
quadratic defect in log partition functions. Convex tangents provide
both inequalities; no derivative interchange is needed. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye.Press
open Marks Angular

variable {d z δ : ℝ} {q : Square}

def ray (d z : ℝ) (n : ℕ) := z * (n:ℝ)^(2-d)
lemma ray_factor {x : ℝ} (hx : 0 < x) :
    x^(2-d) * x^d = x^2 := by
  rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_two]

lemma ray_lo (hd1 : d < 1) (hz : 0 < z) {n : ℕ} (hn : 0 < n) :
    z * (n:ℝ)^(1-d) ≤ ray d z (n+1) - ray d z n := by
  have h : 0 < (n:ℝ) := by positivity
  have e {x : ℝ} (hx : 0 < x) : x^(2-d) = x*x^(1-d) := by
    rw [show 2-d = 1+(1-d) by ring, Real.rpow_add hx,Real.rpow_one]
  rw [ray,ray,Nat.cast_add,Nat.cast_one,e h,e (by positivity)]
  have hm := Real.rpow_le_rpow h.le (show (n:ℝ) ≤ n+1 by linarith) (sub_nonneg.mpr hd1.le)
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ z*((n:ℝ)+1) by positivity)]

lemma ray_hi (hd : 0 < d) (hd1 : d < 1) (hz : 0 < z) {n r : ℕ} (hn : 0 < n) (hr : n ≤ r) :
    ray d z (n+1) - ray d z n ≤ 3 * z * (r:ℝ)^(1-d) := by
  have h : 0 < (n:ℝ) := by positivity
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm := Real.rpow_le_rpow h.le (show (n:ℝ) ≤ r by exact_mod_cast hr) (sub_nonneg.mpr hd1.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3*z))
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^d by positivity)
  have hn' := Real.rpow_le_rpow h.le (show (n:ℝ) ≤ n+1 by linarith) hd.le
  have ha := mul_le_mul_of_nonneg_left hn' (show 0 ≤ ((n:ℝ)+1)^(2-d) by positivity)
  rw [ray_factor (by positivity)] at ha
  rw [ray,ray,Nat.cast_add,Nat.cast_one,sub_mul,mul_assoc z,mul_assoc z _ ((n:ℝ)^d),
    ray_factor h, mul_assoc (3*z), ←Real.rpow_add h,sub_add_cancel,Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_left ha hz.le,mul_le_mul_of_nonneg_left h1 hz.le]

namespace Atlas
variable (A : Atlas d)

lemma changes (hz : 0 < z) (hd : 0 < δ)
    (hl : ∀ n : ℕ, 0 < n → δ * (n:ℝ)^d ≤ A.F .D q (ray d z n) - A.F .N q (ray d z n))
    {r n : ℕ} (hn : 0 < n) (hr : n ≤ r) :
    z * δ * n ≤ A.G q (ray d z (n+1)) - A.G q (ray d z n) +
      3 * z * (r:ℝ)^(1-d) * (A.F .N q (ray d z (n+1)) - A.F .N q (ray d z n)) := by
  have hp := ray_lo A.hd1 hz hn
  have hu := ray_hi A.hd A.hd1 hz hn hr
  have hm : 0 < (n:ℝ) := by positivity
  have ha := hp.trans' (show 0 ≤ z*(n:ℝ)^(1-d) by positivity)
  have hf := A.monotone .N q (sub_nonneg.mp ha)
  have hleft := mul_le_mul hp (hl n hn) (by positivity) ha
  have hright := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hf)
  have he : z * (n:ℝ)^(1-d) * (δ * (n:ℝ)^d) = z*δ*n := by
    rw [mul_mul_mul_comm,←Real.rpow_add hm,sub_add_cancel,Real.rpow_one]
  rw [he] at hleft
  unfold G
  linarith only [hleft,hright,A.tangent .D q (ray d z n) (ray d z (n+1)),
    A.tangent .N q (ray d z (n+1)) (ray d z n)]

lemma growth (hz : 0 < z) (hd : 0 < δ)
    (hl : ∀ n : ℕ, 0 < n → δ * (n:ℝ)^d ≤ A.F .D q (ray d z n) - A.F .N q (ray d z n))
    {r : ℕ} (hr : 0 < r) :
    A.G q z + z*δ*(r:ℝ)*((r:ℝ)-1)/2 ≤ A.G q (ray d z r) +
      3*z*(r:ℝ)^(1-d) * A.F .N q (ray d z r) := by
  suffices h : ∀ n : ℕ,1 ≤ n → n ≤ r →
      A.G q z + z*δ*(n:ℝ)*((n:ℝ)-1)/2 ≤ A.G q (ray d z n) +
        3*z*(r:ℝ)^(1-d) * A.F .N q (ray d z n) from h r hr le_rfl
  intro n hn
  induction n,hn using Nat.le_induction with
  | base =>
    intro _
    have h' : 0 ≤ A.F .N q z := by
      rw [F,first_eq]
      exact ((A.ok z).positive A.hd A.hd1 hz _ _ (fun _ => Drive.win q) _ _).1
    simpa only [ray,Nat.cast_one,Real.one_rpow,mul_one,sub_self,mul_zero,zero_div,add_zero]
      using le_add_of_nonneg_right (a:=A.G q z) (mul_nonneg
        (show 0 ≤ 3*z*(r:ℝ)^(1-d) by positivity) h')
  | succ n hn ih =>
    intro hnr
    have h := A.changes hz hd hl hn (Nat.le_of_succ_le hnr)
    push_cast
    linarith only [h,ih (Nat.le_of_succ_le hnr)]

end Atlas
end Debye.Press
