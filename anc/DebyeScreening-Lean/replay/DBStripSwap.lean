import DBFreePatch
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! An involution exchanging the Gaussian anchor and the common angle.
Its Jacobian has modulus one by the involution identity alone. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Debye.Grid
variable {n : ℕ} (p : Site n) {d A : ℝ}

def strip (p : Site n) := {x : Heights n | x p ∈ Set.Ioc 0 (2*Real.pi)}
def stripZ (p : Site n) (d A : ℝ) := ∫ x in strip p, (box n d A 0 .N).weight x

lemma strip_meas : MeasurableSet (strip p) := (measurable_pi_apply p) measurableSet_Ioc

def swapAnchor : Module.End ℝ (Heights n × ℝ) where
  toFun x := (fun i => x.1 i - x.1 p + x.2,x.1 p)
  map_add' x y := by
    ext i <;> simp only [Prod.fst_add,Pi.add_apply,Prod.snd_add]; ring
  map_smul' a x := by
    ext i <;> simp only [Prod.smul_fst,Pi.smul_apply,Prod.smul_snd,RingHom.id_apply,smul_eq_mul]; ring

lemma swapAnchor_apply (x : Heights n × ℝ) :
    swapAnchor p x = (fun i => x.1 i - x.1 p + x.2,x.1 p) := rfl

lemma swapAnchor_flip (x : Heights n × ℝ) : swapAnchor p (swapAnchor p x) = x := by
  ext i <;> simp [swapAnchor_apply]

lemma swapAnchor_volume : MeasurePreserving (swapAnchor p) (volume.prod volume) (volume.prod volume) := by
  have he : swapAnchor p * swapAnchor p = 1 := LinearMap.ext fun x => swapAnchor_flip p x
  have hd := congrArg LinearMap.det he
  rw [map_mul,map_one] at hd
  have hd' := congrArg abs hd
  rw [abs_mul,abs_one] at hd'
  have ht : |LinearMap.det (swapAnchor p)| = 1 := by
    nlinarith [abs_nonneg (LinearMap.det (swapAnchor p))]
  refine ⟨(swapAnchor p).continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar ((volume : Measure (Heights n)).prod (volume : Measure ℝ))
    (show LinearMap.det (swapAnchor p) ≠ 0 from by intro hx;rw [hx] at ht;norm_num at ht)]
  simp [abs_inv,ht]

def bell (s : ℝ) := Real.exp (-(1/2)*s^2)

lemma bell_pos : 0 < ∫ t, bell t := by
  have h : Integrable bell := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
  apply (integral_pos_iff_support_of_nonneg (fun t => (Real.exp_pos _).le) h).mpr
  change 0 < volume (Function.support bell)
  rw [show Function.support bell = Set.univ from
    Set.eq_univ_of_forall fun x => (Real.exp_pos _).ne']
  exact MeasureTheory.Measure.measure_univ_pos.mpr (NeZero.ne volume)

lemma anchor_split (d : ℝ) (x : Heights n × ℝ) :
    (anchor p d).weight x.1 =
    bell (x.1 p) * (box n d 0 0 .N).weight (swapAnchor p x).1 := by
  simp only [RealBox.weight,bell,←Real.exp_add,anchor,RealBox.phaseSum,box,RealBox.q,swapAnchor_apply]
  simp [ite_mul, sub_sub_sub_cancel_right]
  ring_nf

lemma strip_phase (d A : ℝ) (x : Heights n) :
    (box n d 0 0 .N).weight x * Real.exp ((box n d A 0 .N).phaseSum x) =
      (box n d A 0 .N).weight x := by
  simp only [RealBox.weight,←Real.exp_add,box,RealBox.phaseSum,RealBox.q,zero_mul,sum_const_zero]
  ring_nf
end Debye.Grid
