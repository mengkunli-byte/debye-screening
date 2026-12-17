import DBGridTilt

/-! Exact finite mixed characteristic expansions for arbitrarily many
real smeared tests and signed Borel vertex smears. No distinct-site hypothesis. -/
open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
noncomputable section
namespace Debye.Grid

variable {n k l : ℕ}

def probeMix (c : Fin l → ℝ) (f : Fin l → Test) (s : Fin k → Bool) (w : Fin k → Weight)
    (a : Sample) : ℂ :=
  phase (∑ i, c i * RealField (f i) a) * vertexProd s w a

def charMixed (ν : Law) (c : Fin l → ℝ) (f : Fin l → Test)
    (s : Fin k → Bool) (w : Fin k → Weight) : ℂ :=
  ∫ a, probeMix c f s w a ∂ν

lemma measurable_probeMix (c : Fin l → ℝ) (f : Fin l → Test)
    (s : Fin k → Bool) (w : Fin k → Weight) : Measurable (probeMix c f s w) := by
  have he : Continuous phase := by unfold phase; fun_prop
  exact (he.measurable.comp (Finset.measurable_sum _ (fun i _ =>
    measurable_const.mul (measurable_eval (f i))))).mul (measurable_vertexProd s w)

def charge (s : Bool) : ℝ := if s then 1 else -1

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_sum {α : Type*} (t : Finset α) (x : α → ℝ) :
    phase (∑ i ∈ t, x i) = ∏ i ∈ t, phase (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [sum_insert ha, prod_insert ha, phase_add, ih]

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase, mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma signed_phase (x : ℝ) (s : Bool) : signed (phase x) s = phase (charge s * x) := by
  cases s
  · simp [charge, signed, phase, ← Complex.exp_conj]
  · simp [charge, signed]

lemma signed_mul (x y : ℂ) (s : Bool) : signed (x*y) s = signed x s * signed y s := by
  cases s <;> simp [signed]

lemma signed_sum {α : Type*} (t : Finset α) (x : α → ℂ) (s : Bool) :
    signed (∑ i ∈ t, x i) s = ∑ i ∈ t, signed (x i) s := by
  cases s <;> simp [signed]

def leg (o : Plane) (a d bK : ℝ) (s : Bool) (w : Weight) (i : Site n) : ℂ :=
  amplitude d bK a • signed (∫ y in cell o a i, w y) s

lemma mark_split (o : Plane) (a d bK : ℝ) (s : Bool) (w : Weight) (x : Heights n) :
    signed (mark o a d bK x w) s =
      ∑ i, leg o a d bK s w i * phase (charge s * x i) := by
  rw [mark, signed_sum]
  apply sum_congr rfl
  intro i _
  have h (r : ℝ) (z : ℂ) : signed (r • z) s = r • signed z s := by
    cases s <;> simp [signed]
  rw [h, signed_mul, signed_phase, leg, smul_mul_assoc]

def arraySource (o : Plane) (a : ℝ) (c : Fin l → ℝ) (f : Fin l → Test)
    (s : Fin k → Bool) (j : Fin k → Site n) (i : Site n) : ℝ :=
  (∑ r, c r * a^2 * (f r).1 (location o a i)) +
  ∑ r, if j r = i then charge (s r) else 0

lemma source_read (o : Plane) (a : ℝ) (c : Fin l → ℝ) (f : Fin l → Test)
    (s : Fin k → Bool) (j : Fin k → Site n) (x : Heights n) :
    (∑ i, arraySource o a c f s j i * x i) =
      (∑ r, c r * screen o a x (f r)) + ∑ r, charge (s r) * x (j r) := by
  simp only [arraySource, add_mul, sum_add_distrib, sum_mul]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [screen, ← mul_assoc, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · rw [sum_comm]
    simp [ite_mul]

def smearing (o : Plane) (a d bK : ℝ) (s : Fin k → Bool) (w : Fin k → Weight)
    (j : Fin k → Site n) := ∏ r, leg o a d bK (s r) (w r) (j r)

lemma mix_expand (o : Plane) (a d bK : ℝ) (c : Fin l → ℝ) (f : Fin l → Test)
    (s : Fin k → Bool) (w : Fin k → Weight) (x : Heights n) :
    probeMix c f s w (sample o a d bK x) =
      ∑ j : Fin k → Site n, smearing o a d bK s w j *
        phase (∑ i, arraySource o a c f s j i * x i) := by
  simp only [probeMix, RealField, sample, vertexProd]
  simp_rw [mark_split]
  rw [prod_univ_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [prod_mul_distrib, source_read, phase_add, phase_sum (univ : Finset (Fin k))]
  unfold smearing
  ring

def charArray (μ : Measure (Heights n)) (v : Heights n) :=
  ∫ x, phase (∑ i, v i * x i) ∂μ

theorem charMixed_grid (μ : Measure (Heights n)) [IsFiniteMeasure μ]
    (o : Plane) (a d bK : ℝ) (c : Fin l → ℝ) (f : Fin l → Test)
    (s : Fin k → Bool) (w : Fin k → Weight) :
    charMixed (μ.map (sample o a d bK)) c f s w =
      ∑ j : Fin k → Site n, smearing o a d bK s w j *
         charArray μ (arraySource o a c f s j) := by
  have hi (v : Heights n) : Integrable (fun x : Heights n => phase (∑ i, v i * x i)) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun x =>
      (phase_norm _).le)
    apply Continuous.aestronglyMeasurable
    unfold phase
    fun_prop
  rw [charMixed, integral_map (sample_measurable _ _ _ _).aemeasurable
    (measurable_probeMix c f s w).aestronglyMeasurable]
  simp_rw [mix_expand]
  rw [integral_finsetSum _ (fun j _ => (hi (arraySource o a c f s j)).const_mul
    (smearing o a d bK s w j))]
  exact sum_congr rfl fun _ _ => integral_const_mul _ _

theorem charArray_bare (B : RealBox (Site n)) (hb : B.Grounded) (v : Heights n) :
    charArray B.bare.law v = (Real.exp (-B.dualVar (RealBox.source v)/2) : ℂ) := by
  have he : B.bare.dualVar = B.dualVar := rfl
  have H := B.bare.gaussian_characteristic hb (fun _ => rfl) (RealBox.source v)
  simp_rw [he, RealBox.source_apply] at H
  exact H

theorem charArray_free (p : Site n) (d : ℝ) (hd : 0 < d) (v : Heights n) :
    charArray (((anchor p d).law.prod angleLaw).map readFree) v =
      (Real.exp (-(anchor p d).dualVar (sourceN v)/2) : ℂ) * angleChar (∑ i, v i) := by
  have hc : Continuous (readFree (n := n)) := by
    unfold readFree centered averageH
    fun_prop
  rw [charArray, integral_map hc.aemeasurable
     (show Continuous (fun x : Heights n => phase (∑ i, v i * x i)) by
       unfold phase; fun_prop).aestronglyMeasurable]
  exact free_characteristic p d hd v

end Debye.Grid

