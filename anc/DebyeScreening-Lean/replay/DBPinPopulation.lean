import DBPinPool
import DBPinExchange

/-! A population risk estimate for an arbitrary disjoint family of
horizontal unit traces.  It is the average of the **carrier** boxes,
not the empirical mean of the samples, that uses susceptibility. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Pool
open RealBox Shell Pins SquareBlock
variable {n k m : ℕ} {d z bK C A : ℝ} (P : Pool m n k)

def shift (i : Fin k) (x : Heights m) := P.read i x - fullMean x
def pop (x : Heights m) := (∑ i,P.shift i x) / k

lemma pop_eq (x : Heights m) :
    P.pop x = fieldSum P.rem x + fieldSum (P.bulk-(whole m).vec) x := by
  have hk := P.large
  rw [pop,rem,avg_read,fieldSum_minus,bulk,avg_read,whole_read]
  simp only [shift,read,rem_read,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp
  ring

lemma bulk_zero : (∑ i,(P.bulk - (whole m).vec) i) = 0 := by
  rw [show (∑ i,(P.bulk - (whole m).vec) i) = (∑ i,P.bulk i) - ∑ i,(whole m).vec i by
    simp only [Pi.sub_apply,sum_sub_distrib]]
  rw [P.bulk_total,sum_vec _ (P.row.pos.trans_le P.side),sub_self]

lemma gate_norm : (∑ i,((P.bulk-(whole m).vec) i)^2) ≤ ((n:ℝ)^2)⁻¹ / k := by
  have he : (∑ i, (P.bulk-(whole m).vec) i * (whole m).vec i) = 0 := by
    have h := P.bulk_zero
    rw [whole_vec] at h ⊢
    rw [←sum_mul,h,zero_mul]
  refine le_trans ?_ P.bulk_norm
  apply le_trans (b:=∑ i,((P.bulk i)^2 - 2 * (P.bulk-(whole m).vec) i * (whole m).vec i))
  · apply sum_le_sum
    intro i _
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg ((whole m).vec i)]
  simp only [mul_assoc,sum_sub_distrib,←mul_sum,he,mul_zero,sub_zero,le_refl]

include P in
lemma whole_norm : (∑ i,((whole m).vec i)^2) ≤ ((n:ℝ)^2)⁻¹ / k := by
  have hk := P.large
  have hn := P.row.pos
  have hm := hn.trans_le P.side
  rw [norm_vec,←inv_mul_eq_div,←mul_inv]
  exact (inv_le_inv₀ (by positivity : 0 < (m:ℝ)^2) (by positivity)).mpr
    (by exact_mod_cast P.mass)

lemma pop_meas : Measurable P.pop := by
  unfold pop shift read fullMean
  fun_prop (disch := first | exact (P.box _).probe_meas _)

lemma pop_risk (p : Site m) (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n) :
    Integrable (fun x => (P.pop x)^2) (freeLaw p d (rowAct d z bK n)) ∧
    (∫ x,(P.pop x)^2 ∂freeLaw p d (rowAct d z bK n)) ≤
      (2/stiffness d + 2*C) / k := by
  let μ := freeLaw p d (rowAct d z bK n)
  have hk := P.large
  have hn' := P.row.pos
  have ht (u : Heights m) (hu : ∑ i, u i = 0) :
      Integrable (fun x => (fieldSum u x)^2) μ := by
    simpa only [fieldSum,mul_comm] using freeLaw_integrable p hd (rowAct d z bK n) u hu
  let D := P.bulk-(whole m).vec
  have hs := ((ht P.rem P.rem_zero).const_mul 2).add ((ht D P.bulk_zero).const_mul 2)
  have hu (x : Heights m) : (P.pop x)^2 ≤ 2 * (fieldSum P.rem x)^2 + 2 * (fieldSum D x)^2 := by
    rw [P.pop_eq]
    change (_ + fieldSum D x)^2 ≤ _
    nlinarith [sq_nonneg (fieldSum P.rem x - fieldSum D x)]
  have hi : Integrable (fun x => (P.pop x)^2) μ := by
    refine hs.mono' (P.pop_meas.pow_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (P.pop x)),Pi.add_apply]
    exact hu x
  refine ⟨hi,(integral_mono hi hs hu).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ((ht P.rem P.rem_zero).const_mul _) ((ht D P.bulk_zero).const_mul _),
    integral_const_mul,integral_const_mul]
  have hr := square_var_free p hd ha _ P.rem_zero (by positivity) P.rem_energy
  have hw := h hn P.side p D (Or.inl P.bulk_zero)
  simp only [show (∑ i,D i) = 0 from P.bulk_zero,chargeLoss,ite_true] at hw
  refine (add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left P.gate_norm (by positivity)))
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  field_simp

include P in
lemma angle_risk (p : Site m) (hd : 0 < d)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n) :
    Integrable (fun x => 1 - Real.cos (fullMean x)) (freeLaw p d (rowAct d z bK n)) ∧
    (∫ x,1 - Real.cos (fullMean x) ∂freeLaw p d (rowAct d z bK n)) ≤ C / k := by
  have he := (whole m).sum_vec (P.row.pos.trans_le P.side)
  have hi := loss_int p hd (rowAct d z bK n) _ 1 he.symm
  have hw := h hn P.side p _ (Or.inr he)
  simp only [he,chargeLoss,one_ne_zero,ite_false,whole_read] at hi hw
  refine ⟨hi,(hw.trans (mul_le_mul_of_nonneg_left P.whole_norm (by positivity))).trans_eq ?_⟩
  have h₁ := P.large
  have h₂ := P.row.pos
  field_simp

end Debye.Grid.Pool
