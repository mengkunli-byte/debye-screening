import DBLabels
import DBRSDRadial

/-! Integer winding of the common mode. The two regimes use elementary
one-dimensional bounds; no modular identity is required. -/
open Finset MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Debye.Mass
open Cross
variable {u x : ℝ}

def pulse (u x : ℝ) (k : ℤ) := exp (-u/2 * (x + 2*π*k)^2)
def theta (u x : ℝ) := ∑' k, pulse u x k
def extra (u : ℝ) := 2 * (exp (-u) * (1-exp (-u))⁻¹)

lemma pulse_pos (u x : ℝ) (k : ℤ) : 0 < pulse u x k := exp_pos _

lemma pulse_step (hu : 0 < u) (hx : |x| ≤ π) (n : ℕ) :
    pulse u x (n+1) ≤ pulse u 0 n ∧ pulse u x (n+1) ≤ exp (-u)*exp (-u)^n := by
  have hh : (2*π*n + π)^2 ≤ (x+2*π*((n:ℝ)+1))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [(abs_le.mp hx).1]) _
  have hπ : 2 ≤ π := two_le_pi
  have he : 2*((n:ℝ)+1) ≤ (2*π*n+π)^2 := by
    have ha : 2*((n:ℝ)+1) ≤ (2*(n:ℝ)+2)^2 := by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]
    apply ha.trans
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  simp only [pulse,Int.cast_add,Int.cast_natCast,Int.cast_one,zero_add,←Real.exp_nat_mul,
    ←Real.exp_add,Real.exp_le_exp]
  have h1 : (2*π*n)^2 ≤ (2*π*n + π)^2 :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right pi_pos.le) _
  constructor
  · exact mul_le_mul_of_nonpos_left (h1.trans hh) (by linarith)
  linarith only [mul_le_mul_of_nonpos_left (he.trans hh) (show -u/2 ≤ 0 by linarith)]

lemma pulse_neg (u x : ℝ) (n : ℤ) : pulse u x (-n) = pulse u (-x) n := by
  simp only [pulse,Int.cast_neg]
  congr 1
  ring

lemma step_sum (hu : 0 < u) (hx : |x| ≤ π) :
    Summable (fun n : ℕ => pulse u x (n+1)) := by
  have hg := summable_geometric_of_lt_one (exp_pos (-u)).le (exp_lt_one_iff.mpr (by linarith : -u < 0))
  exact Summable.of_nonneg_of_le (fun n => (pulse_pos _ _ _).le)
    (fun n => (pulse_step hu hx n).2) (hg.mul_left _)

lemma pulse_sum' (hu : 0 < u) (hx : |x| ≤ π) : Summable (pulse u x) := by
  apply Summable.of_add_one_of_neg_add_one (step_sum hu hx)
  simp only [pulse_neg]
  exact step_sum hu (by rwa [abs_neg])

lemma theta_step (hu : 0 < u) (hx : |x| ≤ π) :
    theta u x = (∑' n : ℕ,pulse u x (n+1)) + pulse u x 0 +
      ∑' n : ℕ,pulse u (-x) (n+1) := by
  rw [theta, tsum_of_add_one_of_neg_add_one (step_sum hu hx)
    (show Summable (fun n : ℕ => pulse u x (-(n+1))) by
      simp only [pulse_neg]; exact step_sum hu (by rwa [abs_neg]))]
  simp only [pulse_neg]

lemma theta_upper (hu : 0 < u) (hx : |x| ≤ π) :
    theta u x ≤ 1 + extra u := by
  have hh {y : ℝ} (hy : |y| ≤ π) :
      (∑' n : ℕ,pulse u y (n+1)) ≤ exp (-u) * (1-exp (-u))⁻¹ := by
    have ht : exp (-u) < 1 := exp_lt_one_iff.mpr (by linarith)
    rw [←tsum_geometric_of_lt_one (exp_pos _).le ht,←tsum_mul_left]
    exact (step_sum hu hy).tsum_le_tsum (fun n => (pulse_step hu hy n).2)
      ((summable_geometric_of_lt_one (exp_pos _).le ht).mul_left _)
  have hy : |(-x)| ≤ π := by rwa [abs_neg]
  have h0 : pulse u x 0 ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  rw [theta_step hu hx,extra]
  linarith [hh hx,hh hy]

lemma theta_zero (hu : 0 < u) : 1 ≤ theta u 0 := by
  have hf := pulse_sum' hu (show |(0:ℝ)| ≤ π by simpa using pi_pos.le)
  simpa [theta,pulse] using hf.le_tsum 0 (fun i _ => (pulse_pos _ _ i).le)

lemma theta_near (hu : 0 < u) (hx : |x| ≤ π) :
    theta u x ≤ theta u 0 + 2 := by
  have h0 : |(0:ℝ)| ≤ π := by simpa using pi_pos.le
  have hf : Summable (fun k : ℕ => pulse u 0 k) :=
    (summable_nat_add_iff 1).mp (by simpa using step_sum hu h0)
  have hh := hf.sum_add_tsum_nat_add 1
  simp only [sum_range_one,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at hh
  have hj {y : ℝ} (hy : |y| ≤ π) :
      (∑' n : ℕ,pulse u y (n+1)) ≤ ∑' n : ℕ,pulse u 0 n :=
    (step_sum hu hy).tsum_le_tsum (fun n => (pulse_step hu hy n).1) hf
  have hh0 : pulse u 0 0 = 1 := by simp [pulse]
  have hp : pulse u x 0 ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  rw [theta_step hu hx,theta_step hu h0,neg_zero]
  linarith only [hj hx,hj (by rwa [abs_neg] : |(-x)| ≤ π),hh,hh0,hp]

lemma reduced (x : ℝ) : |principal (π/4) x| ≤ π := by
  obtain ⟨hl,hu⟩ := principal_bounds (show 0 < π/4 by positivity) x
  rw [abs_le]
  constructor <;> linarith

lemma pulse_rotate (u x : ℝ) (n : ℤ) :
    pulse u (principal (π/4) x) (Equiv.addRight (wind (π/4) x) n) = pulse u x n := by
  simp only [pulse,Cross.principal,Equiv.coe_addRight,Int.cast_add]
  congr 1
  ring

lemma pulse_sum (hu : 0 < u) (x : ℝ) : Summable (pulse u x) := by
  simpa only [Function.comp_def,pulse_rotate] using
    (Equiv.addRight (wind (π/4) x)).summable_iff.2 (pulse_sum' hu (reduced x))

lemma theta_shift (u x : ℝ) : theta u (principal (π/4) x) = theta u x := by
  unfold theta
  rw [←(Equiv.addRight (wind (π/4) x)).tsum_eq]
  simp only [pulse_rotate]

lemma theta_le (hu : 0 < u) (x : ℝ) : theta u x ≤ 1 + extra u := by
  rw [←theta_shift]
  exact theta_upper hu (reduced x)

lemma theta_nn (u x : ℝ) : 0 ≤ theta u x :=
  tsum_nonneg fun k => (pulse_pos _ _ k).le

lemma theta_high (hu : 0 < u) (x : ℝ) : theta u x ≤ theta u 0 + 2 := by
  rw [←theta_shift u x]; exact theta_near hu (reduced x)

lemma theta_low (hu : 0 < u) (x : ℝ) :
    exp (-u/2*x^2)*theta u 0 ≤ theta u x := by
  have h' : Summable (fun i : ℤ => pulse u x (-i)) := (pulse_sum hu x).comp_injective (Equiv.neg ℤ).injective
  have ht : (∑' k : ℤ,pulse u x (-k)) = theta u x := (Equiv.neg ℤ).tsum_eq _
  have hb (k : ℤ) : 2 * (exp (-u/2*x^2) * pulse u 0 k) ≤ pulse u x k + pulse u x (-k) := by
    let a := exp (-u/2*x^2) * pulse u 0 k
    let t := 2*π*u*x*k
    have e1 : pulse u x k = a*exp (-t) := by unfold a pulse t;rw [←exp_add,←exp_add];congr 1;ring
    have e2 : pulse u x (-k) = a*exp t := by
      unfold a pulse t;rw [←exp_add,←exp_add,Int.cast_neg];congr 1;ring
    rw [e1,e2,←mul_add,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp t,add_one_le_exp (-t)])
      (mul_nonneg (exp_pos _).le (pulse_pos _ _ _).le)
  have hh := (((pulse_sum hu 0).mul_left (exp (-u/2*x^2))).mul_left 2).tsum_le_tsum hb
    ((pulse_sum hu x).add h')
  rw [tsum_mul_left,tsum_mul_left,(pulse_sum hu x).tsum_add h'] at hh
  change 2 * (_ * theta u 0) ≤ theta u x + ∑' k : ℤ,pulse u x (-k) at hh
  rw [ht] at hh
  linarith only [hh]

lemma theta_grows : Tendsto (fun u => theta u 0) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨n,hn⟩ := exists_nat_gt b
  let s := (range n).image (fun k : ℕ => (k:ℤ))
  have hc : s.card = n := by unfold s;rw [card_image_of_injective _ Nat.cast_injective,card_range]
  have ht : Continuous (fun u => ∑ k ∈ s,pulse u 0 k) := by unfold pulse;fun_prop
  have hh : b < ∑ k ∈ s,pulse 0 0 k := by simpa [pulse,hc]
  filter_upwards [self_mem_nhdsWithin, (ht.tendsto 0).eventually
    (lt_mem_nhds hh) |>.filter_mono nhdsWithin_le_nhds] with u hu hv
  exact hv.le.trans ((pulse_sum hu 0).sum_le_tsum _ (fun i _ => (pulse_pos _ _ _).le))

lemma theta_ratio_limit (x : ℝ) : Tendsto (fun u => theta u x / theta u 0) (𝓝[>] 0) (𝓝 1) := by
  have lo : Tendsto (fun u => exp (-u/2*x^2)) (𝓝[>] 0) (𝓝 1) :=
    (show Continuous (fun u => exp (-u/2*x^2)) by fun_prop).continuousWithinAt.tendsto.mono_right
      (by simp)
  have hi : Tendsto (fun u => 1 + 2/theta u 0) (𝓝[>] 0) (𝓝 1) :=
    by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop theta_grows)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (le_div_iff₀ (zero_lt_one.trans_le (theta_zero hu))).mpr (theta_low hu x)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hp := zero_lt_one.trans_le (theta_zero hu)
  rw [div_le_iff₀ hp,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  exact theta_high hu x

end Debye.Mass
