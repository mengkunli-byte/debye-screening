import DBSourceRep
import DBRawWhite

/-! # Imaginary Cameron–Martin shifts of a finite probe family

The integrality requirement is on the total coefficient of the common
Haar angle only. In the charged sectors the two sides both vanish.
In the neutral sector the centering constant drops out exactly. -/
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace Debye
open Energy
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
  {q : Square} {d : ℝ} {b : Wall} {f : Test} {n : ℕ}

lemma GaussianBox.functionals (hg : GaussianBox b q d μ X) (hd : 0 < d)
    (p : Fin n → Probe) (a : Fin n → ℝ) {u : Fin n → H (energyRegion b q)}
    (h : ∀ i, Variation.Represents (vec b q d) (eval b q (p i)) (u i)) :
    (∫ x, phase (∑ i,a i * X x (p i)) ∂μ) =
      (Real.exp (-(‖∑ i,a i • u i‖^2)/2) : ℂ) * angleFactor b q p a := by
  obtain ⟨v,hv,he⟩ := hg.2.2.2 _ p a
  have hl := (Variation.Represents.combination h a
    (fun s t r c => ⟨comb s t r c,comb_vec _ _ _ _ _⟩)).lub
  have hv' : IsLUB (gaussianEnergySet b q d p a) (‖∑ i,a i • u i‖^2) := by
    convert hl using 1
    ext x
    simp only [gaussianEnergySet,mem_ofPred_eq,Set.mem_range,Variation.score,vec,
      vector_norm hd,eval,Trial,Subtype.exists]
    aesop
  rw [he,hv.unique hv']

def IntegerCharge (q : Square) (p : Fin n → Probe) (a : Fin n → ℝ) : Prop :=
  ∃ m : ℤ, (∑ i,a i * (p i).read q 1) = (m:ℝ)

lemma IntegerCharge.drop (p : Fin n → Probe) (a : Fin n → ℝ) (h : IntegerCharge q p a)
    (hn : angleFactor b q p a ≠ 0) :
    (∑ i,a i * (p i).read q (centerProbe b q f)) = ∑ i,a i * (p i).read q f.1 := by
  by_cases hb : b = .D
  · simp only [hb,centerProbe,ite_true]
  obtain ⟨m,hm⟩ := h
  have h0 : m = 0 := by
    by_contra hm'
    apply hn
    simp only [angleFactor,hb,ite_false,hm]
    exact Grid.angleChar_nonzero hm'
  simp only [read_offset,mul_sub,Finset.sum_sub_distrib]
  simp_rw [mul_left_comm (a _) (offset b q f)]
  rw [← Finset.mul_sum,hm,h0]
  simp

theorem GaussianBox.shift_source (hg : GaussianBox b q d μ X) (hd : 0 < d)
    (hf : tsupport f.1 ⊆ q.inside) (p : Fin n → Probe) (a : Fin n → ℝ)
    (hint : IntegerCharge q p a) :
    (∫ x, phase (X x (.test (f.source d)) + ∑ i,a i * X x (p i)) ∂μ) =
      (Real.exp (-energy d univ f/2 - ∑ i,a i * (p i).read q f.1) : ℂ) *
        ∫ x,phase (∑ i,a i * X x (p i)) ∂μ := by
  let v := vector d (energyRegion b q) f
  choose u hu using fun i => Energy.represent b q hd (p i)
  let p' : Fin (n+1) → Probe := Fin.cons (.test (f.source d)) p
  let a' : Fin (n+1) → ℝ := Fin.cons 1 a
  let u' : Fin (n+1) → H (energyRegion b q) := Fin.cons v u
  have hu' (i) : Variation.Represents (vec b q d) (eval b q (p' i)) (u' i) := by
    cases i using Fin.cases with
    | zero => simpa [p',u',v] using source_rep b hd hf
    | succ j => simpa [p',u'] using hu j
  have ha : angleFactor b q p' a' = angleFactor b q p a := by
    simp only [angleFactor,p',a',Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,source_one d hf,
      mul_zero,zero_add]
  have h₁ := hg.functionals hd p' a' hu'
  rw [ha] at h₁
  simp only [p',a',u',Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,one_mul,one_smul] at h₁
  rw [h₁,hg.functionals hd p a hu]
  by_cases hn : angleFactor b q p a = 0
  · simp [hn]
  have hi : ⟪v, ∑ i,a i • u i⟫ = ∑ i,a i * (p i).read q f.1 := by
    rw [← hint.drop p a hn,real_inner_comm,sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]
    exact congrArg (a i * ·) ((hu i).2 ⟨f,fun _ => hf⟩)
  rw [norm_add_sq_real,hi,show ‖v‖^2 = energy d univ f from source_energy b hd hf,
    ← mul_assoc,← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

end Debye
#print axioms Debye.GaussianBox.shift_source
