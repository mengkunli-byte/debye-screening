import DBAngleExpect
import DBSourceShift

/-! Integer linear combinations of actual continuum probes, as needed for
the target vertex product and the activation factors. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Angular
open Energy
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
    {Q : Square} {b : Wall} {d : ℝ} {ι : Type} [Fintype ι]

structure Frame where
  n : ℕ
  p : Fin n → Probe
  a : Fin n → ℤ

def Frame.apply (f : Frame) (z : Probe → ℝ) := ∑ i,(f.a i:ℝ)*z (f.p i)
def Frame.linear (f : Frame) (Q : Square) (u : Plane → ℝ) := f.apply (Probe.read Q u)
def Frame.unit (p : Probe) : Frame := ⟨1,fun _ => p,fun _ => 1⟩
@[simp] lemma Frame.unit_apply (p : Probe) (z : Probe → ℝ) : (Frame.unit p).apply z = z p := by
  change (∑ _ : Fin 1,((1:ℤ):ℝ)*z p) = z p
  rw [Fintype.sum_unique, Int.cast_one, one_mul]

def markAt (h : Wall) (q : ℤ) : ℤ := if h = .D then 0 else q

def compatible (b : Wall) (Q : Square) (f : Frame) (q : ℤ) : Prop :=
  b ≠ .D → f.linear Q 1 = q

lemma Frame.meas (f : Frame) (h : Measurable X) : Measurable (fun x => f.apply (X x)) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply (f.p i)).comp h)


lemma functionals_aux (hg : GaussianBox b Q d μ X) (hd : 0 < d)
    (P : ι → Probe) (a : ι → ℝ) {v : ι → H (energyRegion b Q)}
    (h : ∀ i, Variation.Represents (vec b Q d) (eval b Q (P i)) (v i)) :
    (∫ x, phase (∑ i,a i * X x (P i)) ∂μ) =
      (Real.exp (-(‖∑ i,a i • v i‖^2)/2) : ℂ) *
        (if b = .D then 1 else Grid.angleChar (∑ i, a i*(P i).read Q 1)) := by
  let e := (Fintype.equivFin ι).symm
  have H := hg.functionals hd (P ∘ e) (a ∘ e) (u:=v ∘ e) (fun i => h (e i))
  change (∫ x, phase (∑ i,a (e i) * X x (P (e i))) ∂μ) =
      (Real.exp (-(‖∑ i,a (e i) • v (e i)‖^2)/2) : ℂ) *
        (if b = .D then 1 else Grid.angleChar (∑ i,a (e i)*(P (e i)).read Q 1)) at H
  have hh (x : Ω) := e.sum_comp (fun i => a i * X x (P i))
  simpa only [hh,e.sum_comp (fun i => a i • v i),
    e.sum_comp (fun i => a i * (P i).read Q 1)] using H

def Reads (b : Wall) (Q : Square) (d : ℝ) (f : Frame) (v : H (energyRegion b Q)) : Prop :=
  Variation.Represents (vec b Q d) (fun u => f.linear Q (centerProbe b Q u.1)) v

theorem frame_law (hg : GaussianBox b Q d μ X) (hd : 0 < d)
    (f : ι → Frame) (q : ι → ℤ) (hc : ∀ i, compatible b Q (f i) (q i)) :
    ∃ v : ι → H (energyRegion b Q), (∀ i, Reads b Q d (f i) (v i)) ∧
      FourierLaw μ (fun x i => (f i).apply (X x)) v (fun i => markAt b (q i)) := by
  choose U hU using fun i (j : Fin (f i).n) => Energy.represent b Q hd ((f i).p j)
  let v i := ∑ j,((f i).a j:ℝ) • (U i j)
  refine ⟨v,fun i => Variation.Represents.combination (hU i) (fun j => ((f i).a j:ℝ))
    (fun s t r c => ⟨Energy.comb s t r c,Energy.comb_vec _ _ _ _ _⟩), fun i =>
    (f i).meas hg.2.1,?_⟩
  intro a
  let κ := Σ i, Fin (f i).n
  let p (k : κ) := (f k.1).p k.2
  let c (k : κ) := (a k.1:ℝ)*((f k.1).a k.2:ℝ)
  have ha := functionals_aux hg hd p c (v:=fun k => U k.1 k.2) (fun k => hU k.1 k.2)
  have hs (z : Probe → ℝ) : ∑ k, c k * z (p k) = ∑ i,(a i:ℝ)*(f i).apply z := by
    simp only [κ,Fintype.sum_sigma,c,p,Frame.apply,Finset.mul_sum,mul_assoc]
  have hv : ∑ k, c k • U k.1 k.2 = lift v a := by
    simp only [κ,Fintype.sum_sigma,c,v,lift,Angular.comb,Finset.smul_sum,smul_smul]
  simp_rw [hv,hs] at ha
  unfold wave
  rw [ha]
  unfold fourier
  by_cases hb : b = .D
  · simp [markAt,hb]
  have hz : (∑ i, (a i:ℝ)*(f i).apply (Probe.read Q 1)) = ((∑ i,a i*q i : ℤ):ℝ) := by
    simp only [Int.cast_sum, Int.cast_mul]
    exact sum_congr rfl fun i _ => congrArg ((a i : ℝ) * ·) (hc i hb)
  simp only [markAt,hb,ite_false,hz]
  by_cases hn : (∑ i,a i*q i) = 0
  · simp [hn]
  · rw [Grid.angleChar_nonzero hn,mul_zero,ite_eq_right hn,Complex.ofReal_zero]
end Debye.Angular
