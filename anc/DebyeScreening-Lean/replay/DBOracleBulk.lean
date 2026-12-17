import DBOracleTransfer
noncomputable section
open Filter MeasureTheory Finset Real
namespace Debye.Grid
variable {d d₀ z bK C : ℝ} {n m : ℕ}

theorem SLoss.neutral (h : SLoss d z bK C) : NeutralChi d z bK C := by
  filter_upwards [eventually_ge_atTop (16:ℕ)] with n hn m hm p u hu
  simpa only [hu,chargeLoss,ite_true] using h hn hm p u (Or.inl hu)

def turnGap := 1-cos (π/8)

lemma turnGap_pos : 0 < turnGap := by
  have hh := cos_lt_cos_of_nonneg_of_le_pi (x:=0) (y:=π/8)
    le_rfl (by linarith [pi_pos]) (by positivity)
  rwa [cos_zero,← sub_pos] at hh

lemma turnGap_le (x : ℝ) (he : π/8 < |Cross.principal (π/4) x|) :
    turnGap ≤ chargeLoss 1 x := by
  obtain ⟨hl,hu⟩ := Cross.principal_bounds (show 0 < π/4 by positivity) x
  have h := cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ π/8)
    (by rw [abs_le]; constructor <;> linarith) he.le
  rw [cos_abs,Cross.principal,show ∀ n : ℤ,8*(π/4)*(n:ℝ) = (n:ℝ)*(2*π) from fun _ => by ring,
    cos_sub_int_mul_two_pi] at h
  simpa [turnGap,chargeLoss] using sub_le_sub_left h 1

theorem SLoss.angle_cost (h : SLoss d z bK C) (hd : 0<d) (hn : 16 ≤ n)
    (hm : n ≤ m) (p : Site m) :
    turnGap * (freeLaw p d (act d z bK (mesh n))).real
      {v | π/8 < |Cross.principal (π/4) (averageH v)|} ≤ C * (n:ℝ)^2 / (m:ℝ)^2 := by
  let f : Heights m := fun _ => ((m:ℝ)^2)⁻¹
  have mp : 0 < m := by omega
  have he : ∑ i, f i = 1 := by
    rw [sum_const,card_univ,site_card,nsmul_eq_mul,Nat.cast_pow]
    exact mul_inv_cancel₀ (by positivity)
  have hs : ∑ i, (f i)^2 = ((m:ℝ)^2)⁻¹ := by
    simp only [f,sum_const,card_univ,site_card,nsmul_eq_mul,Nat.cast_pow]
    field_simp
  have hi := h hn hm p f (Or.inr he)
  rw [he,hs,←div_eq_mul_inv] at hi
  have hb := freeLaw_prob p hd (act d z bK (mesh n))
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => loss_nonneg 1 (fieldSum f x)))
      (loss_int p hd _ f 1 he.symm) turnGap).trans hi)
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) turnGap_pos.le
  intro x hx
  change turnGap ≤ chargeLoss 1 (fieldSum f x)
  rw [show fieldSum f x = averageH x by
    simp only [averageH,site_card,Nat.cast_pow,fieldSum,f,sum_mul,div_eq_mul_inv,mul_comm]]
  exact turnGap_le _ hx

theorem SLoss.angle (h : SLoss d z bK C) (hd : 0<d) : AngleRisk d z bK := by
  intro ε hε
  have hp := turnGap_pos
  have hr : 0 < turnGap * ε := by positivity
  obtain ⟨R,hR⟩ := exists_nat_gt (C / (turnGap*ε))
  filter_upwards [eventually_ge_atTop R,eventually_gt_atTop (0:ℕ)] with s hs hsp
  filter_upwards [eventually_ge_atTop (16:ℕ)] with n hn
  intro p
  have hn' : 0 < n := by omega
  have hsm : n ≤ s*n := Nat.le_mul_of_pos_left _ hsp
  have hms : s*n ≤ 48*(s*n)+1 := by omega
  apply le_of_mul_le_mul_left _ hp
  refine (h.angle_cost hd hn (hsm.trans hms) p).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hc : C ≤ (s:ℝ)^2 * (turnGap*ε) := by
    apply ((div_lt_iff₀ hr).mp hR).le.trans
    have hs2 : R ≤ s^2 := hs.trans (by nlinarith)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs2) hr.le
  have he : (s:ℝ)*n ≤ ((48*(s*n)+1:ℕ):ℝ) := by exact_mod_cast hms
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
  push_cast at *
  refine le_trans (le_of_eq (by ring :
    (s:ℝ)^2*(turnGap*ε)*(n:ℝ)^2 = turnGap*ε*((s:ℝ)*n)^2)) ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) hr.le

theorem Predict.bulk (hd : 0 < d) (hd₀ : d < d₀) (hd₁ : d₀ < 1) (hz : 0 < z)
    (hc : 0 ≤ C) (h : Predict d (hd.trans hd₀) (targetVariance d d₀ z bK) C) :
    NeutralChi d z bK (foldFactor d C) ∧ AngleRisk d z bK ∧
    GridChi d z bK (2 * foldFactor d C) := by
  have hh : SLoss d z bK (foldFactor d C) := h.to_sloss hd hd₀ hd₁ hz hc
  exact ⟨hh.neutral,hh.angle hd,hh.neutral.to_whole.to_dir hd hz.le⟩

end Debye.Grid

