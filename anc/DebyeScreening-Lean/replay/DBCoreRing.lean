import DBCoreAtom
import DBRingMixed

/-! A finite sum of continuum test sources is compressed only at
the level of the variational functional, not by choosing a field
simultaneously linear on an uncountable family. -/
open MeasureTheory Filter Topology Real Finset
noncomputable section
namespace Debye
open Radial GreenCut Grid
variable {d a R : ℝ} {q : Square} {b : Wall} {k l : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
  {x : Fin k → Plane}

lemma comb_read (q : Square) (f : Fin l → Test) (c : Fin l → ℝ) {v : Plane → ℝ}
    (h : Continuous v) :
    (Probe.test (comb f c)).read q v = ∑ i, c i * (Probe.test (f i)).read q v := by
  have hI i : IntegrableOn (fun y => c i * ((f i).1 y * v y)) q.inside :=
    ((f i).int_mul v h).integrableOn.const_mul _
  simp only [Probe.read,comb,sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ => hI i)]
  simp_rw [integral_const_mul]

lemma GaussianBox.single_lub (hg : GaussianBox b q d μ X) (f : Test) :
    ∃ t : ℝ, IsLUB (variational b q d
      (fun u => (Probe.test f).read q (centerProbe b q u))) t := by
  obtain ⟨t,h,_⟩ := hg.2.2.2 1 (fun _ => .test f) (fun _ => 1)
  exact ⟨t, by simpa [gaussianEnergySet,variational] using h⟩

private def stack {α : Type} (g : Fin l → α) (h : Fin k → α) (i : Fin (l+k)) :=
  Sum.elim g h (finSumFinEquiv.symm i)

private lemma stack_sum (g : Fin l → Probe) (h : Fin k → Probe)
    (c : Fin l → ℝ) (b : Fin k → ℝ) (U : Probe → ℝ) :
    (∑ i, stack c b i * U (stack g h i)) =
      (∑ i, c i * U (g i)) + (∑ i, b i * U (h i)) := by
  rw [← (finSumFinEquiv (m:=l) (n:=k)).sum_comp,Fintype.sum_sum_type]
  simp [stack]

theorem GaussianBox.ring_lub (hg : GaussianBox b q d μ X) (c : Fin l → ℝ)
    (f : Fin l → Test) (s : Fin k → Bool) (x : Fin k → Plane) (a : ℝ) :
    ∃ t : ℝ, IsLUB (variational b q d
      (circular b q (comb f c) x (marks s) a)) t ∧
      (0<a → (∀ i, x i ∈ q.core a) →
         mixedRing μ X d a c f s x =
           (exp (-(t + 2*d*(∑ i, (marks s i)^2)*log a)/2):ℂ) *
             angleWall b ((∫ y in q.inside, (comb f c).1 y) + ∑ i,marks s i)) := by
  let P := stack (fun i => Probe.test (f i)) (fun i => Probe.circle (x i) a)
  let A := stack c (marks s)
  obtain ⟨t,ht,h⟩ := hg.2.2.2 _ P A
  refine ⟨t,?_,?_⟩
  · have hP (u : Test) : (∑ i, A i * (P i).read q (centerProbe b q u)) =
        circular b q (comb f c) x (marks s) a u := by
      rw [circular,comb_read _ _ _ (Energy.center_cont ..)]
      exact stack_sum _ _ _ _ (Probe.read q (centerProbe b q u))
    simpa only [gaussianEnergySet,hP,variational] using ht
  intro ha hx
  have hθ : angleFactor b q P A =
      angleWall b ((∫ y in q.inside, (comb f c).1 y) + ∑ i,marks s i) := by
    have h₁ i : (Probe.circle (x i) a).read q 1 = 1 := by
      rw [Probe.read,ite_eq_left ⟨ha,hx i⟩]
      exact Real.circleAverage_const 1 _ _
    have hP : (∑ i, A i * (P i).read q 1) =
        (∫ y in q.inside, (comb f c).1 y) + ∑ i,marks s i := by
      rw [show (∑ i, A i * (P i).read q 1) = _ from
        stack_sum (fun i => Probe.test (f i)) (fun i => Probe.circle (x i) a)
          c (marks s) (Probe.read q 1)]
      simp only [h₁,mul_one]
      rw [← comb_read q f c (v:=1) continuous_const]
      simp only [Probe.read,Pi.one_apply,mul_one]
    rw [angleFactor,hP]
    rfl
  have hM : mixedRing μ X d a c f s x =
      (a^(-d))^k • (∫ ω, phase (∑ i, A i * X ω (P i)) ∂μ) := by
    simp only [mixedRing,jointK,testPhase,ringPhase,P,A,stack_sum,marks,
      phase_add,mul_smul_comm,integral_smul]
  rw [hM,h,hθ]
  simpa only [amplitude,mul_zero,zero_div,exp_zero,one_mul,sub_zero] using
    scaled_gaussian d 0 ha s t
      (angleWall b ((∫ y in q.inside, (comb f c).1 y) + ∑ i,marks s i))

end Debye
