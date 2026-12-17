import DBOnUniform
/-! The sharp logarithmic trial also works with an order-one physical
mass. Its squared L² cost is bounded independent of mesh and pole. -/
open MeasureTheory Filter Topology Finset Real
noncomputable section
namespace Debye.Shell
open Grid Onsager
variable {N R k : ℕ} {d : ℝ}

lemma trial_square (hR : 0 < R) (hr : R ≤ N) (x y : Site N) :
    trial R x y ^ 2 ≤ 8 * (kernel (1/2) x y)^2 := by
  have hN : 0 < N := hR.trans_le hr
  let A := radiusSq (xgap x y) (ygap x y)
  have ha : 1 ≤ A := le_max_left _ _
  have ha' : 0 < A := one_pos.trans_le ha
  have hz {r : ℕ} (h : (r:ℝ)^2 ≤ A) :
      trial R x y ^ 2 ≤ 8 * (unitPower (1/2) N r)^2 := by
    have hv : (r:ℝ)+1 ≤ 2*√A := by
      have ht : (r:ℝ) ≤ √A := (le_sqrt (by positivity) ha'.le).mpr h
      have hs : 1 ≤ √A := (le_sqrt (by norm_num) ha'.le).mpr (by simpa)
      linarith
    have hb : 0 < 2*((N:ℝ)/(r+1)) := by positivity
    have hl : trial R x y ≤ 2 * √(2*((N:ℝ)/(r+1))) := by
      refine max_le (by positivity) ?_
      have ht : (R:ℝ)/√A ≤ 2*((N:ℝ)/(r+1)) := by
        rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
        exact (mul_le_mul (show (R:ℝ) ≤ N by exact_mod_cast hr) hv (by positivity)
          (by positivity)).trans_eq (by ring)
      have hh := log_le_log (by positivity) ht
      rw [log_div (by positivity) (by positivity),log_sqrt ha'.le] at hh
      have hu := log_le_sub_one_of_pos (sqrt_pos_of_pos hb)
      rw [log_sqrt hb.le] at hu
      exact hh.trans (by linarith)
    apply (pow_le_pow_left₀ (trial_nonneg _ _ _) hl 2).trans_eq
    rw [unitPower,←sqrt_eq_rpow,mul_pow,sq_sqrt hb.le,sq_sqrt (by positivity)]
    ring
  rw [kernel]
  rcases le_total (Onsager.axis (1/2) x.1.val y.1) (Onsager.axis (1/2) x.2.val y.2) with h|h
  · rw [min_eq_left h]
    exact hz ((le_add_of_nonneg_right (sq_nonneg (ygap x y:ℝ))).trans (le_max_right _ _))
  · rw [min_eq_right h]
    exact hz ((le_add_of_nonneg_left (sq_nonneg (xgap x y:ℝ))).trans (le_max_right _ _))

lemma together_mass (s : Fin k → Bool) (x : Fin k → Site N) (hN : 0 < N) :
    (mesh N)^2 * ∑ y,together s x y ^ 2 ≤ 8 * rowCost (1/2) * k := by
  have e (y : Site N) :
      together s x y ^ 2 = ∑ i, trial (safe x i) (x i) y ^ 2 := by
    rw [together,square_sum_sparse]
    · simp only [mul_pow,charge_sq,one_mul]
    intro i j hi hj
    by_contra hn
    have he := separated x hn (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj)
    simp [radius,xgap,ygap] at he
  have hs (i : Fin k) : safe x i ≤ N := by
    have hh := near_wall x i
    rw [edgeDist_eq] at hh
    have hi := (x i).1.isLt
    unfold safe
    omega
  simp_rw [e]
  rw [sum_comm,mul_sum]
  have h (i : Fin k) (_ : i ∈ univ) :
      (mesh N)^2 * ∑ y, trial (safe x i) (x i) y ^ 2 ≤ 8 * rowCost (1/2) := by
    have ht := Kbound (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hN (x i)
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro y _
    rw [mul_left_comm (8:ℝ),siteMass,mesh,inv_pow]
    exact mul_le_mul_of_nonneg_left (trial_square (safe_pos x i) (hs i) (x i) y) (by positivity)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (k:ℝ)]
    using sum_le_sum h

def massiveMargin (d : ℝ) := margin d + (2*d)^2*4*rowCost (1/2)

lemma massive_variational (s : Fin k → Bool) (x : Fin k → Site N) (hN : 0 < N)
    (hd : 0 < d) (o : Plane) (a : ℝ) :
    let v := (2*d) • together s x
    2*(d*lengthSum x - massiveMargin d * k) ≤
      2*(∑ y, arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s x y * v y) -
       ((box N d 0 0 .D).q v + (mesh N)^2 * ∑ y, (v y)^2) := by
  dsimp only
  have he : ∑ y,(((2*d) • together s x) y)^2 = (2*d)^2 * ∑ y, together s x y ^ 2 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]
  have ht := mul_le_mul_of_nonneg_left (together_mass s x hN) (sq_nonneg (2*d))
  rw [he,massiveMargin]
  linarith only [ht,variational s x o a d hd .D]

end Debye.Shell
