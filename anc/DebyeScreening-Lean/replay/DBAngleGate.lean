import DBAngleRatio
import DBCircle

/-! Gating an activity off at an exterior point replaces the corresponding
cosine by a constant; these constants cancel from both normalized integrals. -/
open MeasureTheory Finset Set
open scoped Classical
noncomputable section
namespace Debye.Angular
variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {μ : Measure Ω} {X : Ω → Probe → ℝ} {ν : Measure Ψ} {Y : Ψ → Probe → ℝ}
    {Q R : Square} {b c : Wall} {d ε : ℝ} {j : ℤ} {p q : Frame}
    {S T U : Set Plane} {a r : Plane → ℝ}

def Frame.empty : Frame := ⟨0,Fin.elim0,Fin.elim0⟩
@[simp] lemma Frame.empty_apply (z : Probe → ℝ) : Frame.empty.apply z = 0 := by
  change (∑ i : Fin 0, (Fin.elim0 i : ℤ) * z (Fin.elim0 i)) = 0
  exact Fintype.sum_empty _

def gate (S : Set Plane) (ε : ℝ) (y : Plane) :=
  if y ∈ S then Frame.unit (.circle y ε) else Frame.empty

lemma gate_apply (S : Set Plane) (ε : ℝ) (y : Plane) (z : Probe → ℝ) :
    (gate S ε y).apply z = if y ∈ S then z (.circle y ε) else 0 := by
  by_cases hy : y ∈ S <;> simp [hy,gate]

structure Profile (a : Plane → ℝ) : Prop where
  meas : Measurable a
  bdd : ∃ C, ∀ y, |a y| ≤ C

lemma gated (hg : GaussianBox b Q d μ X) (he : 0 < ε)
    (hs : MeasurableSet S) (ha : Profile a) : Bounded a (gate S ε) X := by
  constructor
  · have hm : Measurable (fun z : Plane × Ω => X z.2 (.circle z.1 ε)) :=
      (hg.2.2.1 ε he).comp measurable_swap
    change Measurable (fun z : Plane × Ω => a z.1 * Real.cos ((gate S ε z.1).apply (X z.2)))
    simp_rw [gate_apply]
    exact (ha.meas.comp measurable_fst).mul
      (Measurable.ite (measurable_fst hs) hm measurable_const).cos
  · obtain ⟨C,hC⟩ := ha.bdd
    refine ⟨C,fun y x => ?_⟩
    rw [amp,norm_mul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cosRead.norm ..)).trans (hC y)

def potential (S : Set Plane) (ε : ℝ) (a : Plane → ℝ) (X : Ω → Probe → ℝ) (x : Ω) :=
  ∫ y in S,a y * Real.cos (X x (.circle y ε))

lemma shift_pressure (hg : GaussianBox b Q d μ X) (he : 0 < ε)
    [IsFiniteMeasure (volume.restrict U)]
    (ha : Profile a) (hs : MeasurableSet S) (hU : MeasurableSet U) (hu : S ⊆ U) (x : Ω) :
    pressure (volume.restrict U) a (gate S ε) X x =
      potential S ε a X x + ∫ y in U \ S,a y := by
  let f (y : Plane) := amp a (gate S ε) X y x
  have hi : IntegrableOn f U := (gated hg he hs ha).int x
  have hf : ∫ y in S,f y = ∫ y in S,a y * Real.cos (X x (.circle y ε)) := by
    apply setIntegral_congr_fun hs
    intro y hy
    simp [f,amp,cosRead,gate_apply,hy]
  have hx : ∫ y in U \ S, f y = ∫ y in U \ S, a y := by
    apply setIntegral_congr_fun (hU.diff hs)
    intro y hy
    simp [f,amp,cosRead,gate_apply,hy.2]
  rw [setIntegral_sdiff hs hi hu] at hx
  change (∫ y in U,f y) = _ + _
  unfold potential
  rw [←hf,←hx]
  ring

lemma average_shift (μ : Measure Ω) (t f : Ω → ℝ) (c : ℝ) :
    average μ (fun x => t x + c) f = average μ t f := by
  simp only [average,Real.exp_add,←mul_assoc,integral_mul_const]
  rw [mul_div_mul_right _ _ (Real.exp_pos c).ne']

theorem gated_order (hg : GaussianBox b Q d μ X) (hh : GaussianBox c R d ν Y)
    (hd : 0 < d) (he : 0 < ε) (H : Cuts b Q c R) (ht : Fits b Q c R p q j)
    (hs : MeasurableSet S) (hr : MeasurableSet T)
    [IsFiniteMeasure (volume.restrict U)] (hU : MeasurableSet U)
    (hS : S ⊆ U) (hT : T ⊆ U)
    (hgates : ∀ y, ∃ j, Fits b Q c R (gate S ε y) (gate T ε y) j)
    (ha : Profile a) (hb : Profile r) (hab : ∀ i, |a i| ≤ r i) :
    average μ (potential S ε a X) (cosRead p X) ≤
    average ν (potential T ε r Y) (cosRead q Y) := by
  choose s hs' using hgates
  have hi := order hg hh hd H ht hs' (gated hg he hs ha) (gated hh he hr hb)
    hab (volume.restrict U)
  rw [funext (shift_pressure hg he ha hs hU hS),
    funext (shift_pressure hh he hb hr hU hT),average_shift,average_shift] at hi
  exact hi
end Debye.Angular
