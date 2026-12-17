import DBGradient
import DBLogCircle
import DBLogMean

/-! Evaluating smooth test and circle probes in the energy representation. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Energy
variable {b : Wall} {q : Square}

def offset (b : Wall) (q : Square) (u : Test) :=
  if b = .D then (0 : ℝ) else ⨍ y in q.inside, u.1 y

lemma center_eq (b : Wall) (q : Square) (u : Test) :
    centerProbe b q u = fun y => u.1 y - offset b q u := by
  unfold centerProbe offset
  split <;> simp

lemma center_cont (b : Wall) (q : Square) (u : Test) : Continuous (centerProbe b q u) := by
  rw [center_eq]
  exact u.2.1.continuous.sub continuous_const

lemma comb_center (u v : Trial b q) (r s : ℝ) :
    centerProbe b q (comb u v r s).1 =
      fun x => r * centerProbe b q u.1 x + s * centerProbe b q v.1 x := by
  simp only [center_eq, offset, comb, Test.plus, Test.scale]
  funext x
  split
  · ring
  rw [setAverage_eq, setAverage_eq, setAverage_eq,
    integral_add (u.1.integrable.integrableOn.const_mul r) (v.1.integrable.integrableOn.const_mul s),
    integral_const_mul, integral_const_mul]
  simp only [smul_eq_mul]
  ring

lemma read_mix (q : Square) (p : Probe) {g h : Plane → ℝ} (hg : Continuous g)
    (hh : Continuous h) (r s : ℝ) :
    p.read q (fun x => r * g x + s * h x) = r * p.read q g + s * p.read q h := by
  cases p with
  | test f =>
    simp only [Probe.read,mul_add]
    simp_rw [mul_left_comm (f.val _) r, mul_left_comm (f.val _) s]
    rw [integral_add ((f.int_mul g hg).integrableOn.const_mul r)
      ((f.int_mul h hh).integrableOn.const_mul s), integral_const_mul, integral_const_mul]
  | circle x a =>
    simp only [Probe.read]
    split
    · next ha =>
      have hc : Continuous (fun z : ℂ => (z.re,z.im)) := by fun_prop
      have h₁ : Continuous (fun z : ℂ => r * g (z.re,z.im)) :=
        continuous_const.mul (hg.comp hc)
      have h₂ : Continuous (fun z : ℂ => s * h (z.re,z.im)) :=
        continuous_const.mul (hh.comp hc)
      rw [Real.circleAverage_fun_add
        (h₁.continuousOn.circleIntegrable ha.1.le) (h₂.continuousOn.circleIntegrable ha.1.le)]
      simp_rw [←smul_eq_mul, Real.circleAverage_fun_smul]
    · ring

lemma comb_eval (p : Probe) (u v : Trial b q) (r s : ℝ) :
    eval b q p (comb u v r s) = r * eval b q p u + s * eval b q p v := by
  unfold eval
  rw [comb_center]
  exact read_mix _ _ (center_cont ..) (center_cont ..) _ _

lemma read_meas (q : Square) (a : ℝ) {g : Plane → ℝ} (hg : Continuous g) :
    Measurable (fun x : Plane => (Probe.circle x a).read q g) := by
  let f (p : Plane × ℝ) := g ((circleMap ⟨p.1.1,p.1.2⟩ a p.2).re,
                                (circleMap ⟨p.1.1,p.1.2⟩ a p.2).im)
  have hf : Continuous f := hg.comp (by unfold circleMap; fun_prop)
  have hs : MeasurableSet {x : Plane | 0 < a ∧ x ∈ q.core a} := by
    by_cases h : 0 < a
    · simp only [h,true_and,ofPred_mem_eq]
      exact (isOpen_lt (by fun_prop) continuous_const : IsOpen (q.core a)).measurableSet
    · simp [h]
  simp only [Probe.read, Real.circleAverage_def,intervalIntegral.integral_of_le
    (show 0 ≤ 2 * Real.pi by positivity)]
  exact Measurable.ite hs ((measurable_const (a:=(2*Real.pi)⁻¹)).smul (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 (2*Real.pi)))).measurable) measurable_const

end Debye.Energy
