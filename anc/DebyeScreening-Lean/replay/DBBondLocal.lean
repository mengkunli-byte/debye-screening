import DBBondFactor
import DBLabels

/-!
# A local free-box test dominates the zero-label alarm

Condition on the field first. Each separated collar uses only its own
bonds. Terms where the integer is nonzero need no crossing check in the
real box and are bounded by the corresponding test on the local lift.
-/

noncomputable section
open MeasureTheory Finset
open scoped Classical

namespace Debye.Bond
variable {ι : Type*} {q : ι → ℝ}

lemma mass_pos (h : ∀ u, 0 ≤ q u ∧ q u ≤ 1) (G H : Finset ι) :
    0 ≤ mass q G H :=
  mul_nonneg (prod_nonneg (fun i _ => (h i).1))
    (prod_nonneg (fun i _ => sub_nonneg.mpr (h i).2))

lemma eval_bounds (h : ∀ u, 0 ≤ q u ∧ q u ≤ 1) (G : Finset ι) {f : Finset ι → ℝ}
    (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    0 ≤ eval q G f ∧ eval q G f ≤ 1 := by
  constructor
  · exact sum_nonneg fun s _ => mul_nonneg (mass_pos h _ _) (hf s).1
  · rw [← whole q G]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hf s).2 (mass_pos h _ _)

lemma eval_meas {Ω : Type*} [MeasurableSpace Ω] {Q : Ω → ι → ℝ}
    {f : Ω → Finset ι → ℝ} (hq : ∀ i, Measurable (fun v => Q v i))
    (hf : ∀ s, Measurable (fun v => f v s)) (G : Finset ι) :
    Measurable (fun v => eval (Q v) G (f v)) := by
  exact Finset.measurable_sum _ fun s _ =>
    ((Finset.measurable_prod s fun i _ => hq i).mul
      (Finset.measurable_prod (G \ s) fun i _ => measurable_const.sub (hq i))).mul (hf s)

end Debye.Bond

namespace Debye.RealBox
variable {ι : Type} (B : RealBox ι)

def edgeProb (v : ι → ℝ) (e : ι × ι) := 1-Real.exp (B.shutLog v e)

lemma edgeProb_bounds (h : B.Grounded) (v : ι → ℝ) (e : ι × ι) :
    0 ≤ B.edgeProb v e ∧ B.edgeProb v e ≤ 1 := by
  unfold edgeProb
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (Real.exp_pos _).le⟩
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.1.le)
    (neg_le_iff_add_nonneg.mp (neg_le_abs _))

lemma edgeProb_cont (e : ι × ι) : Continuous (fun v => B.edgeProb v e) := by
  unfold edgeProb shutLog
  fun_prop

lemma edgeProb_mass (v : ι → ℝ) (s : Finset (ι × ι)) :
    Bond.mass (B.edgeProb v) B.bonds s = B.bondProb s v := by
  simp only [Bond.mass,edgeProb,bondProb,sub_sub_cancel]
  congr
  exact Subsingleton.elim _ _

end Debye.RealBox

namespace Debye.Cross
open RealBox
variable {d n R L : ℕ} (B : RealBox (Grid.Site d)) {o x y : Cell}
    {T : ℝ} {J : Cell → Finset (Grid.Site d)}

def bondWindow (o : Cell) (R : ℕ) (x : Cell) :=
  B.bonds.filter fun e => collar o R x (lattice e.1) ∧ collar o R x (lattice e.2)

lemma no_overlap (o : Cell) (R : ℕ) (_hR : 0 < R) (hf : far x y) :
    Disjoint (bondWindow B o R x) (bondWindow B o R y) := by
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_filter.mp he).2.1
  obtain ⟨h₅,h₆,h₇,h₈⟩ := (mem_filter.mp he').2.1
  rcases hf with h|h|h|h <;>
    have hh := Nat.mul_le_mul_right R h <;> rw [add_mul,mul_comm 50] at hh <;> omega

lemma local_bondWindow {S : Finset (Grid.Site d × Grid.Site d)} (hS : S ⊆ B.bonds) :
    LocalLong o R x S ↔ LocalLong o R x (S ∩ bondWindow B o R x) := by
  constructor
  · rintro ⟨w,l,hw,hd,hc⟩
    refine ⟨w,l,?_,hd,hc⟩
    intro i hi
    rcases hw i hi with he|he
    · exact Or.inl (mem_inter.mpr ⟨he,mem_filter.mpr ⟨hS he,hc i hi.le,hc _ hi⟩⟩)
    · exact Or.inr (mem_inter.mpr ⟨he,mem_filter.mpr ⟨hS he,hc _ hi,hc i hi.le⟩⟩)
  · rintro ⟨w,l,hw,hd,hc⟩
    refine ⟨w,l,?_,hd,hc⟩
    intro i hi
    exact (hw i hi).imp (fun he => (mem_inter.mp he).1) (fun he => (mem_inter.mp he).1)

def liftAt (J : Cell → Finset (Grid.Site d)) (L : ℕ) (T : ℝ) (x : Cell)
    (v : Grid.Heights d) : Grid.Heights d :=
  fun i => v i - 8*T*(wind T (avg J L v x):ℝ)

def watch (o : Cell) (R n : ℕ) (J : Cell → Finset (Grid.Site d)) (L : ℕ) (T : ℝ)
    (x : Cell) (v : Grid.Heights d) :=
  if Offset n T (avg J L v) x then (1:ℝ)
  else Bond.eval (B.edgeProb (liftAt J L T x v)) (bondWindow B o R x)
    (fun s => if LocalLong o R x s then 1 else 0)

def checked (o : Cell) (R n : ℕ) (J : Cell → Finset (Grid.Site d)) (L : ℕ) (T : ℝ)
    (x : Cell) (v : Grid.Heights d) (s : Finset (Grid.Site d × Grid.Site d)) : ℝ :=
  if x ∈ alarm o R n J L T (v,s) then 1 else 0

lemma watch_range (h : B.Grounded) (v : Grid.Heights d) :
    0 ≤ watch B o R n J L T x v ∧ watch B o R n J L T x v ≤ 1 := by
  unfold watch
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · apply Bond.eval_bounds (B.edgeProb_bounds h _)
    intro s; split <;> norm_num

lemma checked_le (h : B.Grounded) (hx : x ∈ square n) (v : Grid.Heights d) :
    Bond.eval (B.edgeProb v) (bondWindow B o R x) (checked o R n J L T x v) ≤
      watch B o R n J L T x v := by
  unfold watch
  split
  · exact (Bond.eval_bounds (B.edgeProb_bounds h v) _
      (f:=checked o R n J L T x v) (by intro s; unfold checked; split <;> norm_num)).2
  · rename_i he
    by_cases hz : wind T (avg J L v x) = 0
    · have hl : liftAt J L T x v = v := by ext; simp [liftAt,hz]
      rw [hl]
      exact sum_le_sum fun s _ => le_of_eq (by
        have hi : x ∈ alarm o R n J L T (v,s) ↔ LocalLong o R x s := by
          rw [alarm,mem_filter]
          simp [label,he,hz,hx]
        simp only [checked,hi])
    · apply le_trans _ ((watch_range (o:=o) (J:=J) (R:=R) (n:=n) (T:=T)
        (L:=L) (x:=x) B h v).1.trans (by rw [watch,ite_eq_right he]))
      have hi (s) : x ∉ alarm o R n J L T (v,s) := by
        intro hh
        rcases (mem_filter.mp hh).2 with hn|hn
        · exact he hn
        · exact hz hn.1
      simp [Bond.eval,checked,hi]

end Debye.Cross
