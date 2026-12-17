import DBMassLoss
import DBMassWinding

/-! Aligned susceptibility with a weak uniform mass. The only input is
the phase estimation loss in the unpinned lattice, before any anchoring. -/
noncomputable section
open Finset Real MeasureTheory
namespace Debye
open RealBox Grid
namespace Mass
variable {n : ℕ} {t d : ℝ}

lemma mean_tax [NeZero n] (hd : 0 < d) (ht : 0 < t) (hu : 1 ≤ t*(n:ℝ)^2) (a : ℝ) :
    (∫ x,averageH x^2 ∂(box n d a t .N).law) ≤
      π^2*(∫ x,1-cos (averageH x) ∂(box n d a t .N).law) +
      8 * exp (-(t*n^2)/4) * charge := by
  let B := box n d a t .N
  have hg : B.Grounded := grounded _ _ _ _ _ hd ht.le (Or.inr ht)
  obtain ⟨hi,he⟩ := deposit_int B hg
  have h1 : Integrable (fun x => B.weight x * averageH x^2) := by
    simpa only [uniform_field,sub_zero] using B.raw_square hg (uniformF n) 0
  have h2 : Integrable (fun x => B.weight x * (1-cos (averageH x))) := by
    simpa only [uniform_field] using loss_int_box B hg (uniformF n) angle_ok
  rw [B.eval,B.eval,div_le_iff₀ (B.Z_pos hg),add_mul,mul_assoc,div_mul_cancel₀ _ (B.Z_pos hg).ne',
    mul_assoc,←he,←integral_const_mul,←integral_const_mul,
    ←integral_add (h2.const_mul _) (hi.const_mul _)]
  apply integral_mono h1 ((h2.const_mul _).add (hi.const_mul _))
  intro x
  obtain ⟨k,hk⟩ := weight_tax d a hu x
  exact hk.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (deposit_tax d a ht x k) (by positivity)))

lemma expense {C : ℝ} (hc : 0 ≤ C) (_hn : 0 < n)
    {K X Y w v : ℝ} (hk : 2*C + 2*π^2*C ≤ K) (hk' : 16*charge ≤ K) (hk'' : 4 ≤ K)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hY' : Y/(n:ℝ)^2 ≤ X) (hT : 1 ≤ t*(n:ℝ)^2)
    (hv : 0 ≤ v) (_hw : 0 ≤ w) (hw' : w ≤ X) :
    2*(C*v*w) + 2*Y*(π^2*(C*v/(n:ℝ)^2) + 8*exp (-(t*n^2)/4)*charge) ≤
      K * (v*X + exp (-t*n^2/K)*Y) := by
  have h1 := mul_le_mul_of_nonneg_left hw' (show 0 ≤ 2*C*v by positivity)
  have h2 := mul_le_mul_of_nonneg_left hY' (show 0 ≤ 2*π^2*C*v by positivity)
  have h3 := mul_le_mul_of_nonneg_right hk (mul_nonneg hv hX)
  have e4 : exp (-(t*n^2)/4) ≤ exp (-t*n^2/K) := by
    rw [Real.exp_le_exp, neg_mul]
    have : 0 < K := by linarith
    rw [div_le_div_iff₀ (by norm_num) this]
    linarith [mul_le_mul_of_nonneg_right hk'' (show 0 ≤ t*(n:ℝ)^2 by linarith)]
  have h4 := mul_le_mul_of_nonneg_right
    (mul_le_mul hk' e4 (exp_pos _).le (show 0 ≤ K by linarith)) hY
  simp only [div_eq_mul_inv] at *
  linarith only [h1,h2,h3,h4]

end Mass
open Mass

theorem Grid.SLoss.realChi {d z bK C : ℝ} (h : SLoss d z bK C)
    (hc : 0 ≤ C) (hd : 0 < d) (hz : 0 < z) :
    ∃ K : ℝ,0 < K ∧ ∀ N n : ℕ, 16 ≤ N → (N:ℝ)*K ≤ n → ∀ t : ℝ, 1 ≤ t*n^2 →
      ∀ u : Heights n, (∫ x,(fieldSum u x)^2 ∂(box n d (act d z bK (mesh N)) t .N).law) ≤
        K*((N:ℝ)^2 * ∑ i,(u i)^2 + Real.exp (-t*n^2/K)*(∑ i,u i)^2) := by
  let K := 4 + 2*C + 2*π^2*C + 16*Mass.charge
  have hc' : 0 ≤ 2*π^2*C := by positivity
  have hk : 4 ≤ K := by unfold K;linarith [Mass.charge_pos]
  refine ⟨K, by linarith, ?_⟩
  intro N n hN hn t hu u
  have hm : N ≤ n := by
    have h' := (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N)
      (show 1 ≤ K by linarith)).trans hn
    exact_mod_cast h'
  have hnn : 0 < n := by omega
  let : NeZero n := ⟨by omega⟩
  have ht : 0 < t := pos_of_mul_pos_left (zero_lt_one.trans_le hu) (sq_nonneg _)
  let a := act d z bK (mesh N)
  have hz' := warm_loss h hd hz hN hm ht (projected u) (Or.inl (proj_sum _))
  simp only [proj_sum,chargeLoss,ite_true] at hz'
  have he := (mean_tax hd ht hu a).trans (add_le_add
    (mul_le_mul_of_nonneg_left (warm_angle h hd hz hN hm ht) (sq_nonneg _)) le_rfl)
  refine (test_pair _ (grounded n d a t .N hd ht.le (Or.inr ht)) u).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hz' (by norm_num))
      (mul_le_mul_of_nonneg_left he (by positivity))).trans ?_)
  have hw : 0 ≤ ∑ i,projected u i^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hq : 0 ≤ (∑ i,u i)^2/(n:ℝ)^2 := by positivity
  apply expense hc hnn _ _ hk _ _ _ hu _ hw _
  · unfold K;linarith [Mass.charge_pos]
  · unfold K;linarith
  · positivity
  · positivity
  · linarith [proj_cost u]
  · positivity
  linarith [proj_cost u]

end Debye
#print axioms Debye.Grid.SLoss.realChi
