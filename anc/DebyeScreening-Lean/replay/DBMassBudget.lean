import DBMassTrace
import DBMassScale
/-! The contact excess, not the UV charge count, controls the resolvent error. -/
noncomputable section
open MeasureTheory Real Finset
namespace Debye.Mass
open Grid RealBox
variable {n : ℕ} {d h s t a D U L T η R : ℝ} {μ ν : Measure (Heights n)}

def spotTotal (μ : Measure (Heights n)) (a : ℝ) := ∑ i,spot μ a i

lemma spotTotal_eq (μ : Measure (Heights n)) [IsFiniteMeasure μ] (a : ℝ) :
    spotTotal μ a = ∫ x,a * ∑ i,cos (x i) ∂μ := by
  unfold spotTotal spot
  simp_rw [mul_sum]
  exact (integral_finsetSum _ (fun i _ => spot_int μ a i)).symm

lemma total_tab [IsFiniteMeasure μ] (hw : Sized n d h U L) (a : ℝ) :
    (∑ i,tab μ a (tile d h U i)) = L * spotTotal μ a := by
  simp_rw [tab_eq]
  rw [sum_comm]
  simp only [←sum_mul,hw.col,spotTotal,mul_sum]

lemma tariff_cost (hw : Sized n d h U L)
    (ho : ∀ i,spot μ a i ≤ spot ν a i) :
    tariff ν a d h - tariff μ a d h ≤ U * (spotTotal ν a - spotTotal μ a) := by
  simp only [tariff,spotTotal,←sum_sub_distrib,mul_sum,←mul_sub]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw.cap i i) (sub_nonneg.mpr (ho i))

lemma rebate_cost [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hw : Sized n d h U L)
    (hd : 0 < d) (hh : 0 < h)
    (ho : ∀ i j,pair μ a sin i j - pair ν a sin i j ≤ pair ν a cos i j - pair μ a cos i j) :
    rebate μ a d h - rebate ν a d h ≤
      U * ∑ i,(tag ν a (tile d h U i) i - tag μ a (tile d h U i) i) := by
  simp only [rebate,tag_pair,←sum_sub_distrib,mul_sum,←mul_sub]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply (mul_le_mul_of_nonneg_left (ho i j) (gram_nn hd hh i j)).trans_eq
  rw [←mul_assoc, tile,mul_div_cancel₀ _ hw.pos.ne']

lemma pulse_budget (hw : Sized n d h U L) (hd : 0 < d) (hh : 0 < h)
    (hs : 0 < s) (hst : s ≤ t) (ha : 0 ≤ a) (hD : 0 ≤ D) (hc : Stamp n d a t D)
    (hT : 0 < T) (ht' : T ≤ 1) (htd : T*L*D ≤ 1/2) (he : 0 < η) (he' : η ≤ T) :
    let μ := (box n d a s .N).law
    let ν := (box n d a t .N).law
    rebate μ a d h - rebate ν a d h ≤
      U*((1+D*η*L)*(spotTotal ν a-spotTotal μ a)+n^2*(8*D*(η/T)^2))/η := by
  let μ := (box n d a s .N).law
  let ν := (box n d a t .N).law
  have hi : IsProbabilityMeasure μ := prob _ (tuned_ground hd hs (fun _ => a : Heights n))
  have hj : IsProbabilityMeasure ν := prob _ (tuned_ground hd (hs.trans_le hst) (fun _ => a : Heights n))
  let f (i : Site n) := tag ν a (tile d h U i) i - tag μ a (tile d h U i) i
  have h1 : η * (∑ i,f i) ≤
      ∑ i, (spot ν a i-spot μ a i + D*η*(tab ν a (tile d h U i) -
      tab μ a (tile d h U i))+8*D*(η/T)^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    exact pulse_tag hd hs hst ha hD hc (hw.row hd hh i).1 (hw.row hd hh i).2
      (hw.mass i).le hT ht' htd he.le he' i
  have h2 : η * (∑ i,f i) ≤
      (1+D*η*L)*(spotTotal ν a-spotTotal μ a)+n^2*(8*D*(η/T)^2) := by
    apply h1.trans_eq
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_sub_distrib,
      sum_sub_distrib,total_tab hw,total_tab hw,sum_const,card_univ,site_card,
      nsmul_eq_mul,Nat.cast_pow]
    unfold spotTotal
    ring
  apply (rebate_cost (μ:=μ) (ν:=ν) hw hd hh (fun i j => pair_order hd hs hst ha i j)).trans
  rw [le_div_iff₀ he, mul_assoc, mul_comm _ η]
  exact mul_le_mul_of_nonneg_left h2 hw.pos.le

end Debye.Mass
