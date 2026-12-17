import DBPinVessel
import DBRatioESEval

/-!
# Section 5.1: actual marginal densities and local tests

A test is a bounded nonnegative function of an arbitrary set of sites.
There is no monotonicity requirement; independent local bond noise
can have been integrated out first.
-/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J S : Finset ι} {A B : RealBox ι}
  {F G : (ι → ℝ) → ℝ}

def probe (B : RealBox ι) (S : Finset ι) (F : (ι → ℝ) → ℝ) :=
  (∫ u,B.weight (put S u) * F (put S u)) / fibre B S 0

lemma released (F : (ι → ℝ) → ℝ) :
    (∫ u,F (put univ u)) = ∫ x,F x := by
  let e : (univ : Finset ι) ≃ ι := ⟨Subtype.val,fun i => ⟨i,mem_univ i⟩,
    fun i => rfl,fun _ => rfl⟩
  let f := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
  have hf : MeasurePreserving f := volume_measurePreserving_piCongrLeft _ _
  have he : ⇑(put (univ : Finset ι)) = ⇑f := by
    funext u i
    rw [put_mem _ (mem_univ i)]
    simp [f,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft',e]
  rw [he]
  exact hf.integral_comp' F

lemma fibre_all (B : RealBox ι) : fibre B univ 0 = B.Z := by
  unfold fibre
  simp only [zero_add]
  exact released _

lemma probe_all (B : RealBox ι) (F : (ι → ℝ) → ℝ) :
    probe B univ F = ∫ x,F x ∂B.law := by
  rw [probe,fibre_all,B.eval]
  exact congrArg (· / B.Z) (released (fun x => B.weight x * F x))

structure TestOn (F : (ι → ℝ) → ℝ) (I : Finset ι) : Prop where
  me : Measurable F
  lo : ∀ x, 0 ≤ F x
  hi : ∀ x, F x ≤ 1
  same : ∀ x y : ι → ℝ,(∀ i ∈ I,x i = y i) → F x = F y

omit [Fintype ι] [DecidableEq ι] in
lemma TestOn.mono (h : TestOn F I) (h' : I ⊆ J) : TestOn F J :=
  ⟨h.me,h.lo,h.hi,fun _ _ he => h.same _ _ (fun i hm => he i (h' hm))⟩

omit [Fintype ι] in
lemma TestOn.mul (h : TestOn F I) (h' : TestOn G J) : TestOn (F*G) (I ∪ J) := by
  refine ⟨h.me.mul h'.me,fun x => mul_nonneg (h.lo x) (h'.lo x),
    fun x => (mul_le_of_le_one_right (h.lo x) (h'.hi x)).trans (h.hi x),?_⟩
  intro x y he
  exact congrArg₂ (· * ·) (h.same _ _ fun i hi => he _ (mem_union_left _ hi))
    (h'.same _ _ fun i hi => he _ (mem_union_right _ hi))

lemma TestOn.int (h : TestOn F I) (hs : Admits B S)
    (ha : ∀ i,0 ≤ B.activity i) :
    Integrable (fun u => B.weight (put S u) * F (put S u)) := by
  have hb := hs.weight_int ha 0
  simp only [zero_add] at hb
  exact bounded_product hb
    (h.me.comp (put S).continuous_of_finiteDimensional.measurable)
    (fun u => by simp only [abs_of_nonneg (h.lo _)];exact h.hi _)

lemma TestOn.release (h : TestOn F J) (hs : Admits B (I ∪ J))
    (ha : ∀ i,0 ≤ B.activity i) (hd : Disjoint I J) :
    Integrable (fun v => fibre B I (put J v) * F (put J v)) ∧
    (∫ v,fibre B I (put J v) * F (put J v)) =
      ∫ w,B.weight (put (I ∪ J) w) * F (put (I ∪ J) w) := by
  have hi := Pins.release (f:=fun x => B.weight x * F x) (y:=0) hd
    (by simpa only [zero_add] using h.int hs ha)
  have he (v : J → ℝ) (u : I → ℝ) : F (put J v + put I u) = F (put J v) := by
    apply h.same
    intro i hj
    simp [put_not u (disjoint_right.mp hd hj)]
  simpa only [zero_add,he,integral_mul_const,fibre] using hi

lemma TestOn.probe_int (h : TestOn F J) (hs : B.Grounded)
    (ha : ∀ i,0 ≤ B.activity i) :
    Integrable (fun v => fibre B Jᶜ (put J v) * F (put J v)) ∧
    (∫ v,fibre B Jᶜ (put J v) * F (put J v)) = ∫ x,B.weight x * F x := by
  have hi := h.release (admits_all hs _) ha disjoint_compl_left
  rw [show Jᶜ ∪ J = univ from by ext i; simp; tauto] at hi
  exact ⟨hi.1,hi.2.trans (released (fun x => B.weight x * F x))⟩

end Debye.Pins
