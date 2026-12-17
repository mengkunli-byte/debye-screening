import DBFoldRisk
import DBDirPad
open MeasureTheory Finset Filter
noncomputable section
namespace Debye.Grid
open RealBox
variable {n r m : ℕ} {d d₀ z C : ℝ}

def chargeLoss (q x : ℝ) := if q = 0 then x^2 else 1-Real.cos x

lemma loss_nonneg (q x : ℝ) : 0 ≤ chargeLoss q x := by
  unfold chargeLoss
  split
  · exact sq_nonneg _
  · exact sub_nonneg.mpr (Real.cos_le_one _)

lemma loss_ok (q : ℝ) : Admissible (chargeLoss q) ∧ Continuous (chargeLoss q) := by
  unfold chargeLoss
  by_cases h : q = 0
  · simp only [h, ite_true]
    exact ⟨square_ok,by fun_prop⟩
  · simp only [h, ite_false]
    exact ⟨angle_ok,by fun_prop⟩

lemma loss_period (q : ℝ) (h : q = 0 ∨ q = 1) :
    Function.Periodic (chargeLoss q) (q * (2*Real.pi)) := by
  intro x
  rcases h with rfl | rfl <;> simp [chargeLoss]

lemma loss_shift (q x y : ℝ) :
    chargeLoss q (x+y) ≤ 2*chargeLoss q x + 2*y^2 := by
  unfold chargeLoss
  split
  · nlinarith only [sq_nonneg (x-y)]
  have hi (t : ℝ) : 1-Real.cos t = 2*(Real.sin (t/2))^2 := by
    have he := Real.cos_two_mul (t/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    nlinarith only [he,Real.sin_sq_add_cos_sq (t/2)]
  rw [hi,hi,add_div]
  have hs := Real.abs_sin_sub_sin_le (x/2+y/2) (x/2)
  rw [add_sub_cancel_left] at hs
  have hh := sq_le_sq.mpr hs
  nlinarith only [hh,sq_nonneg y,
    sq_nonneg (Real.sin (x/2+y/2)-2*Real.sin (x/2))]

lemma loss_int (p : Site m) (hd : 0 < d) (A : ℝ)
    (f : Heights m) (q : ℝ) (hq : q = ∑ i,f i) :
    Integrable (fun x => chargeLoss q (fieldSum f x)) (freeLaw p d A) := by
  have := freeLaw_prob p hd A
  by_cases h : q = 0
  · simpa [chargeLoss,h,fieldSum,mul_comm] using
      freeLaw_integrable p hd A f (hq.symm.trans h)
  simp only [chargeLoss,h,ite_false]
  have hc : Continuous (fun x => 1-Real.cos (fieldSum f x)) := by unfold fieldSum; fun_prop
  refine (integrable_const (μ:=freeLaw p d A) (2:ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  linarith [Real.neg_one_le_cos (fieldSum f x)]

lemma cost_remainder (p : Site m) (hd : 0 < d) {A:ℝ} (ha : 0 ≤ A)
    (hn : 0 < n) (h : Strip n (r*n) m) (f : Heights m) (q : ℝ) (hq : q = ∑ i, f i) :
    (∫ x, chargeLoss q (fieldSum f x) ∂freeLaw p d A) ≤
    2 * (∫ x, chargeLoss q (fieldSum (carried h f) x) ∂freeLaw p d A) +
    2 * (204 / stiffness d * (n:ℝ)^2 * ∑ i, f i^2) := by
  have hr : ∑ i, (f-carried h f) i = 0 := by simp [sum_sub_distrib,carry_total hn]
  have ia := loss_int p hd A f q hq
  have ib := loss_int p hd A (carried h f) q ((carry_total hn h f).trans hq.symm).symm
  have ic : Integrable (fun x => (fieldSum (f-carried h f) x)^2) (freeLaw p d A) := by
    simpa only [fieldSum,mul_comm] using freeLaw_integrable p hd A (f-carried h f) hr
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (carry_gap p hd ha hn h f) (by norm_num : (0:ℝ) ≤ 2)))
  rw [← integral_const_mul, ← integral_const_mul,←integral_add (ib.const_mul _) (ic.const_mul _)]
  refine integral_mono ia ((ib.const_mul _).add (ic.const_mul _)) fun x => ?_
  have he : fieldSum f x = fieldSum (carried h f) x + fieldSum (f-carried h f) x := by
    simp only [fieldSum,Pi.sub_apply,sub_mul,sum_sub_distrib]
    ring
  rw [he]
  exact loss_shift _ _ _

/-- A finite, *purely Gaussian* prediction problem on each coarse square.
Only phases of the noisy field may be used as data. -/
def Predict (d : ℝ) (hd₀ : 0 < d₀) (D C : ℝ) : Prop :=
  ∀ {r : ℕ}, ∀ (b : Site r) (v : Heights r), ((∑ i,v i) = 0 ∨ (∑ i,v i) = 1) →
  ∃ F : (Site r → ℂ) → ℝ, Measurable F ∧
    err b d hd₀ D v (chargeLoss (∑ i,v i)) F ≤ ENNReal.ofReal (C * ∑ i, (v i)^2)

def foldFactor (d C : ℝ) := 8*C + 408 / stiffness d

def SLoss (d z bK C : ℝ) : Prop :=
  ∀ {n m : ℕ}, 16 ≤ n → n ≤ m → ∀ (p : Site m) (f : Heights m),
  ((∑ i, f i)=0 ∨ (∑ i,f i)=1) →
  (∫ x, chargeLoss (∑ i,f i) (fieldSum f x) ∂freeLaw p d (act d z bK (mesh n))) ≤
      C * (n:ℝ)^2 * ∑ i, (f i)^2

variable {bK : ℝ}

theorem Predict.to_sloss (hd : 0 < d) (hd₀ : d < d₀) (hd₁ : d₀ < 1) (hz : 0 < z)
    (hc : 0 ≤ C) (h : Predict d (hd.trans hd₀) (targetVariance d d₀ z bK) C) :
    SLoss d z bK (foldFactor d C) := by
  intro n m hn hm p f hf
  have hn' : 0 < n := by omega
  let r := m/n
  have hr : 0 < r := Nat.div_pos hm hn'
  have ht : Strip n (r*n) m :=
    ⟨Nat.le_mul_of_pos_left n hr,Nat.div_mul_le_self m n, by
      have := Nat.mod_lt m hn'
      have := Nat.mod_add_div m n
      dsimp [r]
      rw [Nat.mul_comm (m/n)]
      omega⟩
  let b : Site r := (⟨0,hr⟩,⟨0,hr⟩)
  let q := ∑ i, f i
  let v := push ht f
  have hv : ∑ j, v j = q := push_total ht f
  obtain ⟨F,hF,herr⟩ := h b v (by rwa [hv])
  rw [hv] at herr
  have hp := partial_oracle hd hd₀ hd₁ hz bK hn ht.fit p b v
    (loss_ok q).1 (loss_ok q).2 (by rw [hv]; exact loss_period _ hf)
    (loss_nonneg _) hF
  have h0 : 0 ≤ C * ∑ i, v i^2 := by positivity
  have h1 := (ENNReal.ofReal_le_ofReal_iff h0).mp (hp.trans herr)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (push_sq ht f) hc)
  refine (cost_remainder p hd (micro_activity hn' hz bK d).le hn' ht f q rfl).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h2
    (by norm_num : (0:ℝ) ≤ 2)) le_rfl) ?_
  unfold foldFactor
  exact le_of_eq (by ring)

end Debye.Grid

