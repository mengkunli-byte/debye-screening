import DBMassCorr
import DBMassLoss

/-! Comparison on a common massless high-frequency test, from positivity
of the covariance defect and a neutral low-pass estimate. -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace Debye.Mass
open RealBox Grid
variable {n : ℕ} {d h s t a b L : ℝ} {μ ν : Measure (Heights n)}

def High (d h : ℝ) (i : Site n) : Heights n := fun j =>
  (if j=i then 1 else 0) - h * G d h i j
def Low (d h : ℝ) (i : Site n) : Heights n := fun j => h * projected (G d h i) j

lemma high_f (hd : 0 < d) (hh : 0 < h) (i : Site n) (x : Heights n) :
    fieldSum (High d h i) x = J d h 0 x i := by
  rw [J_eq hd hh]
  simp [fieldSum,High,Y,sub_mul,sum_sub_distrib,mul_assoc,mul_sum];ring

lemma low_f (d h : ℝ) (i : Site n) (x : Heights n) :
    fieldSum (Low d h i) x = h * fieldSum (projected (G d h i)) x := by
  simp only [Low,fieldSum,mul_assoc,mul_sum]

lemma sum_f (hd : 0 < d) (hh : 0 < h) (i : Site n) (x : Heights n) :
    fieldSum (High d h i + Low d h i) x = Grid.centered x i := by
  have he : fieldSum (High d h i+ Low d h i) x =
      fieldSum (High d h i) x + fieldSum (Low d h i) x := by
    simp only [fieldSum,Pi.add_apply,add_mul,sum_add_distrib]
  have hr : h*∑ j,G d h i j = 1 := aux_row hd hh i
  rw [he,high_f hd hh,low_f,proj_field,J_eq hd hh]
  unfold Y Grid.centered
  linear_combination -(averageH x) * hr

lemma v_law (B : RealBox (Site n)) (hg : B.Grounded) :
    Integrable V B.law := by
  unfold V W
  apply integrable_finsetSum
  intro i _
  have he (x : Heights n) : Grid.centered x i = fieldSum (projected (Pi.single i 1)) x := by
    rw [proj_field]
    simp [Grid.centered,fieldSum,Pi.single_apply]
  simp_rw [he]
  exact sq_of_box _ hg _

lemma v_free [NeZero n] (hd : 0 < d) (p : Site n) (a : ℝ) :
    Integrable V (freeLaw p d a) := by
  unfold V W
  apply integrable_finsetSum
  intro i _
  have he (x : Heights n) : Grid.centered x i = fieldSum (projected (Pi.single i 1)) x := by
    rw [proj_field]
    simp [Grid.centered,fieldSum,Pi.single_apply]
  simp_rw [he]
  simpa [chargeLoss] using loss_int p hd a (projected (Pi.single i 1)) 0 (proj_sum _).symm

theorem v_limit [NeZero n] (hd : 0 < d) (ha : 0 ≤ a) (p : Site n) :
    Tendsto (fun s => ∫ x,V x ∂(box n d a s .N).law) (𝓝[>] 0)
      (𝓝 (∫ x,V x ∂freeLaw p d a)) :=
  law_limit p hd ha (by unfold V W Grid.centered averageH;fun_prop) V_step
    (fun x => sum_nonneg fun _ _ => sq_nonneg _) (v_free hd p a)
    (fun s hs => v_law _ (grounded _ _ _ _ _ hd hs.le (Or.inr hs)))

lemma split_var (H : ∀ v,Sq μ v) (u v : Heights n) :
    var μ (u+v) + var μ (u-v) = 2*var μ u + 2*var μ v := by
  unfold var
  rw [←integral_add (H _) (H _),←integral_const_mul,←integral_const_mul,
    ←integral_add ((H _).const_mul _) ((H _).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [fieldSum,Pi.add_apply,Pi.sub_apply,add_mul,sub_mul,sum_sub_distrib,sum_add_distrib]
  ring

def Quiet (μ : Measure (Heights n)) (L : ℝ) :=
  ∀ (v : Heights n), (∑ i,v i) = 0 → var μ v ≤ L*∑ i,v i^2

theorem quiet_act {z bK C : ℝ} {N : ℕ} (hf : SLoss d z bK C) (hd : 0 < d) (hz : 0 < z)
    (hN : 16 ≤ N) (hn : N ≤ n) (ht : 0 < t) :
    Quiet (box n d (act d z bK (mesh N)) t .N).law (C*N^2) := by
  intro v h
  simpa only [var,h,chargeLoss,ite_true] using warm_loss hf hd hz hN hn ht v (Or.inl h)

lemma low_var [NeZero n] (hl : Quiet μ L) (hp : 0 ≤ L) (d h : ℝ) (i : Site n) :
    var μ (Low d h i) ≤ h^2*L*∑ j,G d h i j ^ 2 := by
  have he : var μ (Low d h i) = h^2*var μ (projected (G d h i)) := by
    unfold var;simp only [low_f,mul_pow,integral_const_mul]
  rw [he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (hl _ (proj_sum _)).trans
  apply mul_le_mul_of_nonneg_left _ hp
  exact le_trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))) (proj_cost _).le

theorem split_high [NeZero n] (hd : 0 < d) (hh : 0 < h)
    (hm : ∀ v,Sq μ v) (hn : ∀ v,Sq ν v) (ho : ∀ v,var ν v ≤ var μ v)
    (hl : Quiet μ L) (hp : 0 ≤ L) :
    (∫ x,V x ∂μ) - (∫ x,V x ∂ν) ≤
      2*(trace μ d h 0 - trace ν d h 0) + 2*(h^2*L)*gain n d h := by
  have hv (ρ : Measure (Heights n)) (hρ : ∀ v,Sq ρ v) :
      (∫ x,V x ∂ρ) = ∑ i,var ρ (High d h i+Low d h i) := by
    unfold V W
    simp_rw [←sum_f hd hh]
    exact integral_finsetSum _ fun i _ => hρ _
  rw [hv _ hm,hv _ hn,trace,trace,gain,←sum_sub_distrib,←sum_sub_distrib,
    mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp_rw [←high_f hd hh]
  change var μ _ - var ν _ ≤ 2*(var μ _-var ν _) + _
  have hx : 0 ≤ var ν (Low d h i) := integral_nonneg (fun _ => sq_nonneg _)
  linarith only [hx,low_var hl hp d h i,ho (High d h i-Low d h i),
    split_var hm (High d h i) (Low d h i),split_var hn (High d h i) (Low d h i)]

end Debye.Mass
