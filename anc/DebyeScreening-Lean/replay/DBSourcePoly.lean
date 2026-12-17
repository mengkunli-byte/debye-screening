import DBSourceRaw

/-! Pair a polynomial with its reweighting, without assuming that a
complex displacement preserves conjugation of the two vertex signs. -/
open MeasureTheory Filter Topology Set Finset
open scoped ComplexConjugate
noncomputable section
namespace Debye
open Grid

inductive SourcePair (f : Test) : (Sample → ℂ) → (Sample → ℂ) → Prop
  | basis {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight) :
      SourcePair f (vertexProd s w) (vertexProd s fun i => liftWeight f (s i) (w i))
  | scale {P Q : Sample → ℂ} (z : ℂ) (h : SourcePair f P Q) :
      SourcePair f (fun a => z * P a) (fun a => z * Q a)
  | add {P Q R S : Sample → ℂ} (h : SourcePair f P Q) (j : SourcePair f R S) :
      SourcePair f (fun a => P a + R a) (fun a => Q a + S a)

namespace SourcePair
variable {P Q R S : Sample → ℂ} {f : Test}

lemma poly (h : SourcePair f P Q) : MarkPoly P ∧ MarkPoly Q := by
  induction h with
  | basis s w => exact ⟨.basis _ _,.basis _ _⟩
  | scale z _ ih => exact ⟨ih.1.scale _,ih.2.scale _⟩
  | add _ _ ih ik => exact ⟨ih.1.add ik.1,ih.2.add ik.2⟩

lemma mul (h : SourcePair f P Q) (j : SourcePair f R S) :
    SourcePair f (fun a => P a * R a) (fun a => Q a * S a) := by
  induction h with
  | basis s w =>
    induction j with
    | basis t v =>
      convert basis (f:=f) (Fin.append s t) (Fin.append w v) using 1
      · exact funext fun x => (vertexProd_append _ _ _ _ _).symm
      · funext a
        simp only [vertexProd,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
    | scale z _ ih => simpa only [mul_left_comm] using ih.scale z
    | add _ _ ih ik => simpa only [mul_add] using ih.add ik
  | scale z _ ih => simpa only [mul_assoc] using ih.scale z
  | add _ _ ih ik => simpa only [add_mul] using ih.add ik

lemma one : SourcePair f (fun _ => 1) (fun _ => 1) := by
  convert basis (f:=f) (k:=0) Fin.elim0 Fin.elim0 using 1 <;> funext x <;> simp [vertexProd]

lemma pow (h : SourcePair f P Q) (n : ℕ) :
    SourcePair f (fun a => P a ^ n) (fun a => Q a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (f:=f))
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma truncated (h : SourcePair f P Q) (n : ℕ) :
    SourcePair f (fun a => expTrunc n (P a)) (fun a => expTrunc n (Q a)) := by
  induction n with
  | zero => simpa [expTrunc] using (one (f:=f)).scale 0
  | succ n ih =>
    simp only [expTrunc,Finset.sum_range_succ,div_eq_inv_mul] at ih ⊢
    exact ih.add ((h.pow n).scale _)

lemma entry (f : Test) (w : Weight) :
    SourcePair f (fun a => a.2 w) (fun a => a.2 (liftWeight f true w)) := by
  convert basis (f:=f) (k:=1) (fun _ => true) (fun _ => w) using 1 <;>
    funext x <;> simp [vertexProd,signed]

lemma conj_entry (f : Test) (w : Weight) :
    SourcePair f (fun a => conj (a.2 w)) (fun a => conj (a.2 (liftWeight f false w))) := by
  convert basis (f:=f) (k:=1) (fun _ => false) (fun _ => w) using 1 <;>
    funext x <;> simp [vertexProd,signed]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
  {V : Ω → Weight → ℂ} {q : Square} {d : ℝ} {b : Wall}

theorem identity (h : SourcePair f P Q) (hg : GaussianBox b q d μ X)
    (hv : VertexLimit q d μ X V) (hd : 0 < d) (hd1 : d < 1) (hf : tsupport f.1 ⊆ q.inside) :
    (∫ x, phase (RealField (f.source d) x) * P x ∂μ.map (rawSample X V)) =
      sourceMass d f * ∫ x, Q x ∂μ.map (rawSample X V) := by
  have := hg.raw_prob hv
  have he := hg.raw_exp hv hd hd1
  have hi {U : Sample → ℂ} (hp : MarkPoly U) :
      Integrable (fun x => phase (RealField (f.source d) x) * U x) (μ.map (rawSample X V)) := by
    simpa only [realAngle,Fintype.sum_unique,one_mul] using hp.mixed
      (fun _ : Fin 1 => (1:ℝ)) (fun _ => f.source d) he
  induction h with
  | basis s w => exact hg.lift_raw hv hd hd1 hf s w
  | scale z h ih =>
    simp_rw [mul_left_comm (phase _) z,integral_const_mul]
    rw [ih,mul_left_comm]
  | add h j ih ij =>
    simp_rw [mul_add,integral_add (hi h.poly.1) (hi j.poly.1),
      integral_add (h.poly.2.integrable he) (j.poly.2.integrable he),ih,ij, mul_add]
end SourcePair

def twist (z : ℝ) (p m : Weight) (a : Sample) : ℂ :=
  (z:ℂ)/2 * (a.2 p + conj (a.2 m))

lemma twist_poly (z : ℝ) (p m : Weight) : MarkPoly (twist z p m) :=
  ((MarkPoly.entry p).add (MarkPoly.conj_entry m)).scale _

lemma twist_pair (f : Test) (z : ℝ) (w : Weight) :
    SourcePair f (twist z w w) (twist z (liftWeight f true w) (liftWeight f false w)) :=
  ((SourcePair.entry f w).add (SourcePair.conj_entry f w)).scale _

lemma twist_eq (z : ℝ) (w : Weight) (a : Sample) :
    twist z w w a = (perturbVertex z w a : ℂ) := by
  rw [twist,Complex.add_conj,perturbVertex]; push_cast; ring

end Debye
