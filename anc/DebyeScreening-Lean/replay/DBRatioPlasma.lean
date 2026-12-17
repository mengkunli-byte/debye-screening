import DBFinite
import DBVertexTransfer
import DBPlasmaSeq

/-!
# From complex field insertions to physical factorial correlations

Everything on the left side of the limiting formula is a sum over
particle numbers and labelled positions, not a field expectation.
A test attached to a particle is not conjugated for negative charges.
-/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Plasma
variable {d z Z c : ℝ} {Q q r : Square} {ν μ : Law}


def partition (d z : ℝ) (Q : Square) := ∑' k,term d z Q k

def statistic (s : Bool) (w : Weight) {k : ℕ} (x : Positions k) : ℂ :=
  ∑ i : Fin k, w (x (i,s))

def singleMean (d z : ℝ) (Q : Square) (s : Bool) (w : Weight) : ℂ :=
  (∑' k, weight z k * ∫ x in config Q k, statistic s w x * density d k x) /
    (partition d z Q : ℂ)

def doubleMean (d z : ℝ) (Q : Square) (s t : Bool) (w u : Weight) : ℂ :=
  (∑' k, weight z k * ∫ x in config Q k, statistic s w x * statistic t u x * density d k x) /
    (partition d z Q : ℂ)

/-- On disjoint supports, the double mark has no diagonal part even
when both signs coincide. -/
def connected (d z : ℝ) (Q : Square) (s t : Bool) (w u : Weight) : ℂ :=
  doubleMean d z Q s t w u - singleMean d z Q s w * singleMean d z Q t u

def adapted (s : Bool) (w : Weight) : Weight :=
  if s then w else
  ⟨fun x=>star (w x),by simpa only [norm_star] using w.bdd,
    continuous_star.measurable.comp w.meas,by
    refine HasCompactSupport.of_support_subset_isCompact w.compact ?_
    exact fun x hx=>subset_closure (s:=Function.support w)
      (show w x ≠ 0 from fun e=>hx (by change star (w x)=0;rw [e,star_zero]))⟩

lemma adapt_apply (s : Bool) (w : Weight) (x : Plane) :
    signed (adapted s w x) s=w x := by cases s <;> simp [signed,adapted]

lemma adapt_support (s : Bool) (w : Weight) :
    Function.support (adapted s w) = Function.support w := by
  ext x;cases s <;> simp [Function.mem_support,adapted]

lemma adapt_local (s : Bool) (w : Weight) (h : w.localTo Q) : (adapted s w).localTo Q := by
  intro x hx
  cases s <;> simp [adapted,h x hx]

lemma adapt_mark (s : Bool) (w : Weight) {k : ℕ} (x : Positions k) :
    marked s (adapted s w) x=statistic s w x := by simp only [marked,statistic,adapt_apply]

lemma unit_disjoint {D : ℝ} (hd : UnitPair q r D) {w u : Weight}
    (hw : w.localTo q) (hu : u.localTo r) :
    Disjoint (Function.support w) (Function.support u) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h := hd.2.2.2 x (by_contra fun h=>hx (hw x h)) x (by_contra fun h=>hy (hu x h))
  have h' := hd.2.2.1
  simp [sep] at h
  linarith

lemma finite_connected (hp : 0<Z) (hz : Normalizer d z Q Z)
    (hm : insertion d z Q ν Z) (s t : Bool) (w u : Weight)
    (hu : Disjoint (Function.support w) (Function.support u)) :
    connected d z Q s t w u =
      ((z:ℂ)/2)^2 * ccov ν (Vertex (adapted s w) s) (Vertex (adapted t u) t) := by
  have hu' : Disjoint (Function.support (adapted s w)) (Function.support (adapted t u)) := by
    simpa only [adapt_support]
  obtain ⟨_,_,h₁,h₂⟩ := hm s t _ _ hu'
  have h₃ := (hm t s _ _ hu'.symm).2.2.2
  simp only [adapt_mark] at h₁ h₂ h₃
  unfold connected doubleMean singleMean partition
  simp only [weight,hz.2.tsum_eq,h₁.tsum_eq,h₂.tsum_eq,h₃.tsum_eq,ccov]
  have hn : (Z:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

def Expansions (d z : ℝ) : Prop :=
  ∀ Q, 0 < partition d z Q ∧ Normalizer d z Q (partition d z Q) ∧
    ∀ (s t : Bool) (w u : Weight), Disjoint (Function.support w) (Function.support u) →
    (∀ k, IntegrableOn (fun x => statistic s w x * density d k x) (config Q k)) ∧
    (∀ k, IntegrableOn (fun x => statistic s w x * statistic t u x * density d k x)
        (config Q k)) ∧
    Summable (fun k => weight z k * ∫ x in config Q k, statistic s w x * density d k x) ∧
    Summable (fun k => weight z k *
        ∫ x in config Q k, statistic s w x * statistic t u x * density d k x)

lemma expansions {F : Family} {Z : Partitions}
    (hf : finiteFamily d z F Z) (hi : identification d z F Z) : Expansions d z := by
  intro Q
  obtain ⟨hz,hm⟩ := hi Q
  have e : partition d z Q = Z .P Q := hz.2.tsum_eq
  rw [e]
  refine ⟨(hf .P Q).normalized.1,hz,?_⟩
  intro s t w u hu
  obtain ⟨ha,hb,h₁,h₂⟩ := hm s t (adapted s w) (adapted t u) (by simpa only [adapt_support])
  simp only [adapt_mark] at ha hb h₁ h₂
  exact ⟨hb,ha,h₂.summable,h₁.summable⟩

lemma limit_connected {F : Family} {Z : Partitions}
    (hf : finiteFamily d z F Z) (hi : identification d z F Z)
    (hv : VertexMoments (F .P) μ) (s t : Bool) (w u : Weight)
    (hu : Disjoint (Function.support w) (Function.support u)) :
    Tendsto (fun Q => connected d z Q s t w u) Square.exhaust
      (𝓝 (((z:ℂ)/2)^2 * ccov μ (Vertex (adapted s w) s) (Vertex (adapted t u) t))) := by
  refine ((MarkLimit.single (VertexMoments.marks hv) s t (adapted s w) (adapted t u)).const_mul _).congr'
    (Eventually.of_forall fun Q => ?_)
  exact (finite_connected (hf .P Q).normalized.1 (hi Q).1 (hi Q).2 s t w u hu).symm

end Debye.Plasma

