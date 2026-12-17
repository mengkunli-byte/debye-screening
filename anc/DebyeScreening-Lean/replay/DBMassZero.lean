import DBMassOrder
import DBMassTilt

/-! Limit at vanishing quadratic mass for periodic square and angle tests. -/
noncomputable section
open MeasureTheory Finset Real Filter
open scoped Topology
namespace Debye.Mass
open RealBox Grid
variable {n : ℕ} {d a b s t : ℝ}

lemma charge_int (B : RealBox (Site n)) (hg : B.Grounded)
    (u : Heights n) (q : ℝ) :
    Integrable (fun x => chargeLoss q (fieldSum u x)) B.law := by
  have := B.prob hg
  by_cases h : q = 0
  · simpa [chargeLoss,h] using (fieldSum_mem u (B.coord_L2 hg)).integrable_sq
  refine (integrable_const (μ:=B.law) (2:ℝ)).mono'
    ((loss_ok q).2.comp (show Continuous (fieldSum u) by unfold fieldSum;fun_prop)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (loss_nonneg _ _)]
  simp only [chargeLoss,h,ite_false]
  linarith [Real.neg_one_le_cos (fieldSum u x)]

lemma field_step (u x : Heights n) (k : ℤ) :
    fieldSum u (x+step k) = fieldSum u x + (∑ i,u i)*(2*π*k) := by
  simp only [step,fieldSum,Pi.add_apply,mul_add,sum_add_distrib,←sum_mul]

lemma charge_limit [NeZero n] (p : Site n) (hd : 0 < d) (ha : 0 ≤ a)
    (u : Heights n) (hu : (∑ i,u i)=0 ∨ (∑ i,u i)=1) :
    Tendsto (fun s => ∫ x,chargeLoss (∑ i,u i) (fieldSum u x) ∂(box n d a s .N).law)
      (𝓝[>] 0) (𝓝 (∫ x,chargeLoss (∑ i,u i) (fieldSum u x) ∂freeLaw p d a)) := by
  apply law_limit p hd ha ((loss_ok _).1.meas.comp
    (show Measurable (fieldSum u) by unfold fieldSum;fun_prop)) _ (fun _ => loss_nonneg _ _)
    (loss_int p hd a u _ rfl) (fun _ hs =>
      charge_int _ (grounded _ _ _ _ _ hd hs.le (Or.inr hs)) _ _)
  intro x k
  simp only [Function.comp_apply,field_step]
  rcases hu with e|e
  · rw [e,zero_mul,add_zero]
  rw [e,one_mul,chargeLoss,chargeLoss,mul_comm (2*π),cos_add_int_mul_two_pi]
  norm_num

lemma free_loss [NeZero n] (p : Site n) (hd : 0 < d) (ha : 0 ≤ a) (hb : a ≤ b)
    (ht : 0 < t) (u : Heights n) (hu : (∑ i,u i)=0 ∨ (∑ i,u i)=1) :
    (∫ x,chargeLoss (∑ i,u i) (fieldSum u x) ∂(box n d b t .N).law) ≤
      ∫ x,chargeLoss (∑ i,u i) (fieldSum u x) ∂freeLaw p d a := by
  apply ge_of_tendsto (charge_limit p hd ha u hu)
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds ht : Set.Iio t ∈ 𝓝 0) |> mem_nhdsWithin_of_mem_nhds] with s hs hst
  exact loss_order hd (show 0 < s from hs) (show s ≤ t from le_of_lt hst)
    (a:=fun _ => a) (b:=fun _ => b) (fun _ => ha) (fun _ => hb) u (loss_ok _).1

def uniformF (n : ℕ) : Heights n := fun _ => ((n:ℝ)^2)⁻¹

lemma uniform_field (x : Heights n) : fieldSum (uniformF n) x = averageH x := by
  simp only [averageH,site_card,Nat.cast_pow,fieldSum,uniformF,←mul_sum,div_eq_inv_mul]

lemma uniform_charge [NeZero n] : ∑ i,uniformF n i = 1 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [uniformF,sum_const,card_univ,site_card,nsmul_eq_mul,Nat.cast_pow]
  exact mul_inv_cancel₀ (by positivity)

lemma uniform_sq [NeZero n] : ∑ i,(uniformF n i)^2 = ((n:ℝ)^2)⁻¹ := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [uniformF,sum_const,card_univ,site_card,nsmul_eq_mul,Nat.cast_pow]
  field_simp

lemma theta_cost {C z bK : ℝ} {N : ℕ} (h : SLoss d z bK C) (hN : 16 ≤ N)
    (hn : N ≤ n) (p : Site n) :
    (∫ x,1-cos (averageH x) ∂freeLaw p d (act d z bK (mesh N))) ≤ C*N^2/(n:ℝ)^2 := by
  let : NeZero n := ⟨by omega⟩
  have hu := h hN hn p (uniformF n) (Or.inr uniform_charge)
  simpa only [uniform_field,uniform_charge,uniform_sq,chargeLoss,one_ne_zero,ite_false,
    div_eq_mul_inv] using hu

end Debye.Mass
