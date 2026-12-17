import DBMassZero

/-! Zero-mean and integral-charge tests on an aligned warm law. -/
noncomputable section
open Finset MeasureTheory Real
namespace Debye.Mass
open Grid RealBox
variable {N n : ℕ} {d z bK C t : ℝ}

lemma warm_loss (h : SLoss d z bK C) (hd : 0 < d) (hz : 0 < z)
    (hN : 16 ≤ N) (hn : N ≤ n) (ht : 0 < t) (u : Heights n)
    (hu : (∑ i,u i) = 0 ∨ (∑ i,u i) = 1) :
    (∫ x,chargeLoss (∑ i,u i) (fieldSum u x)
      ∂(box n d (act d z bK (mesh N)) t .N).law) ≤ C*N^2*∑ i,(u i)^2 := by
  let : NeZero n := ⟨by omega⟩
  let p : Site n := (0,0)
  have ha : 0 ≤ act d z bK (mesh N) := by unfold act amplitude mesh; positivity
  exact (free_loss p hd ha le_rfl ht u hu).trans (h hN hn p u hu)

lemma warm_angle (h : SLoss d z bK C) (hd : 0 < d) (hz : 0 < z)
    (hN : 16 ≤ N) (hn : N ≤ n) (ht : 0 < t) :
    (∫ x,1-cos (averageH x) ∂(box n d (act d z bK (mesh N)) t .N).law) ≤
      C*N^2/(n:ℝ)^2 := by
  let : NeZero n := ⟨by omega⟩
  simpa only [uniform_field,uniform_charge,uniform_sq,chargeLoss,one_ne_zero,ite_false,
    div_eq_mul_inv] using warm_loss h hd hz hN hn ht (uniformF n) (Or.inr uniform_charge)

def projected (v : Heights n) : Heights n := fun i => v i - (∑ j,v j)*uniformF n i

lemma proj_sum [NeZero n] (v : Heights n) : ∑ i,projected v i = 0 := by
  simp only [projected,sum_sub_distrib,←mul_sum,uniform_charge,mul_one,sub_self]

lemma proj_field (v x : Heights n) :
    fieldSum (projected v) x = fieldSum v x - (∑ j,v j)*averageH x := by
  rw [←uniform_field]
  simp only [projected,fieldSum,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]

lemma proj_cost [NeZero n] (v : Heights n) :
    ∑ i,(projected v i)^2 + (∑ i,v i)^2/(n:ℝ)^2 = ∑ i,(v i)^2 := by
  have he : ∑ i,(projected v i)^2 =
      ∑ i,(v i^2 - (2*(∑ i,v i)*((n:ℝ)^2)⁻¹)*v i + (∑ i,v i)^2 * uniformF n i^2) :=
    sum_congr rfl fun i _ => by unfold projected uniformF;ring
  rw [he,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,uniform_sq]
  ring

lemma test_pair (B : RealBox (Site n)) (hg : B.Grounded) (v : Heights n) :
    (∫ x,(fieldSum v x)^2 ∂B.law) ≤ 2*(∫ x,(fieldSum (projected v) x)^2 ∂B.law) +
      (2*(∑ i,v i)^2)*(∫ x,averageH x^2 ∂B.law) := by
  have hi (u : Heights n) := (fieldSum_mem u (B.coord_L2 hg)).integrable_sq
  have hr : Integrable (fun x => averageH x ^ 2) B.law := by
    simpa only [uniform_field] using hi (uniformF n)
  rw [←integral_const_mul,← integral_const_mul,
    ←integral_add ((hi _).const_mul _) (hr.const_mul _)]
  apply integral_mono (hi _) (((hi _).const_mul _).add (hr.const_mul _))
  intro x
  change fieldSum v x^2 ≤ 2 * fieldSum (projected v) x^2 + _ * averageH x^2
  rw [proj_field]
  nlinarith only [sq_nonneg (fieldSum v x - 2*(∑ i,v i)*averageH x)]

end Debye.Mass
