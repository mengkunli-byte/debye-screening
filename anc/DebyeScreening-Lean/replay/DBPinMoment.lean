import DBFoldRisk
import DBRatioInterp

/-! Uniform exponential domination on neutral directions of the
massless periodic vessel. -/
open Finset MeasureTheory Filter
noncomputable section
namespace Debye.Grid
open RealBox
variable {m : ℕ} {d A V : ℝ}

def bellTest (y : ℝ) := Real.exp y + Real.exp (-y)

lemma bell_pos' (y : ℝ) : 0 < bellTest y := by unfold bellTest; positivity

lemma bell_diff (x y : ℝ) :
    bellTest (x+y) - bellTest (x-y) =
      (Real.exp x - Real.exp (-x))*(Real.exp y - Real.exp (-y)) := by
  simp only [bellTest,sub_eq_add_neg,neg_add,neg_neg,Real.exp_add]
  ring

theorem free_mgf (p : Site m) (hd : 0 < d) (ha : 0 ≤ A)
    (u : Heights m) (hu : ∑ i, u i = 0) (hV : 0 ≤ V)
    (hp : ∀ x, (fieldSum u x)^2 ≤ V*(anchor p d).q x) :
    Integrable (fun x => bellTest (fieldSum u x)) (freeLaw p d A) ∧
    (∫ x,bellTest (fieldSum u x) ∂freeLaw p d A) ≤ 2*Real.exp (V/2) := by
  have := quotientBare_prob p hd
  have := (anchor p d).prob (anchored p d hd)
  let T (x : Heights m) := bellTest (fieldSum u x)
  let J := sensor (ι:=Site m) (fun _ => A) 0
  have hz : 0 < ∫ x, J x ∂quotientBare p d :=
    integral_exp_pos (realSensor_int p hd (fun _ => A) 0)
  have hc : Continuous T := by unfold T bellTest fieldSum; fun_prop
  have hr (x : Heights m × ℝ) : T (readFree x) = T x.1 := by
    simp only [T,fieldSum,readFree,centered,mul_add,mul_sub,
      sum_add_distrib,sum_sub_distrib,←sum_mul,hu,zero_mul,sub_zero,add_zero]
  have ht := (anchor p d).field_mgf u (anchored p d hd) (fun _ => le_rfl) hV hp
  have hi : Integrable T (quotientBare p d) := by
    rw [quotientBare,integrable_map_measure hc.aestronglyMeasurable read_cont.aemeasurable]
    simp only [Function.comp_def,hr]
    exact ht.1.comp_fst angleLaw
  have hcost : (∫ x,T x ∂quotientBare p d) ≤ 2*Real.exp (V/2) := by
    rw [quotientBare,integral_map read_cont.aemeasurable hc.aestronglyMeasurable]
    simp_rw [hr]
    rw [integral_fun_fst T]
    simpa only [T,bellTest,probReal_univ,one_smul] using ht.2
  have hJ : Continuous J := by unfold J sensor; fun_prop
  have hw : Integrable (fun x => J x * T x) (quotientBare p d) := by
    apply (hi.const_mul (Real.exp (∑ _ : Site m, |A|))).mono'
      (hJ.mul hc).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_of_pos (mul_pos (show 0 < J x from Real.exp_pos _) (show 0 < T x from bell_pos' _))]
    exact mul_le_mul_of_nonneg_right (sensor_upper _ _ _) (bell_pos' _).le
  have he : (fun x => Real.exp ((box m d A 0 .N).phaseSum x)) = J := by
    ext x
    simp [J,phaseSum,sensor,box]
  have hT : periodic T := fun x t => (hr (x,t+2*Real.pi)).trans (hr (x,t)).symm
  have hp' : periodic (fun x => J x*T x) :=
    fun x t => congrArg₂ (·*·) (realSensor_periodic _ _ x t) (hT x t)
  have h1 : periodic (fun _ : Heights m => (1:ℝ)) := fun _ _ => rfl
  have heq : (∫ x,J x*T x ∂quotientBare p d) ≤
      (∫ x,T x ∂quotientBare p d)*(∫ x,J x ∂quotientBare p d) := by
    have hg := free_cross hd hc continuous_const hJ (hJ.mul hc)
      hT h1 (realSensor_periodic _ _) hp' hi (integrable_const _)
      (realSensor_int p hd _ _) hw
    rw [integral_const,probReal_univ,one_smul,one_mul] at hg
    apply hg
    intro c
    let L (x : Heights m) := fieldSum u x + fieldSum u c/2
    have hk := (realSensor_psd 0 0 A le_rfl (fun _ => ha) c).diag
      (fun x => Real.exp (L x) - Real.exp (-L x))
    convert hk using 1
    funext v w
    have e₁ : fieldSum u (c+v+w) = L v+L w := by
      simp only [L,fieldSum,Pi.add_apply,mul_add,sum_add_distrib];ring
    have e₂ : fieldSum u (v-w) = L v-L w := by
      simp only [L,fieldSum,Pi.sub_apply,mul_sub,sum_sub_distrib];ring
    have h0 : sensor 0 0 (c+v+w) = 1 := by simp [sensor]
    simp only [Pi.mul_apply,T,J,e₁,e₂,h0,←bell_diff]
    ring
  unfold freeLaw
  refine ⟨?_,?_⟩
  · apply (integrable_tilted_iff (by rw [he]; exact realSensor_int p hd _ _) _).mpr
    simp only [show ∀ x,Real.exp ((box m d A 0 .N).phaseSum x) = J x from congrFun he]
    exact hw
  · rw [integral_tilted,he]
    simp only [smul_eq_mul,div_mul_eq_mul_div,show ∀ x,Real.exp ((box m d A 0 .N).phaseSum x) = J x from congrFun he]
    rw [integral_div]
    apply le_trans _ hcost
    exact (div_le_iff₀ hz).mpr heq

end Debye.Grid
