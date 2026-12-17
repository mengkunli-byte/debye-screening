import DBPlasmaSlot

/-! Counting distinct ordered labels gives the factorial second moment,
also when two marks of the same sign are inserted. -/

open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Plasma

variable {d : ℝ} {q : Square} {μ : Law}

private theorem marked_spread (s : Bool) (w : Weight) (d : ℝ) (k : ℕ) :
    (fun x => marked s w x * density d k x) =
      fun x => ∑ i, Plasma.slot (i,s) w x * density d k x := by
  ext x
  simp [marked,slot,sum_mul]

private theorem marked2_spread (s t : Bool) (w u : Weight) (d : ℝ) (k : ℕ) :
    (fun x => marked s w x * marked t u x * density d k x) =
      fun x => ∑ i, ∑ j, Plasma.slot (i,s) w x * Plasma.slot (j,t) u x * density d k x := by
  ext x
  simp [marked,slot,sum_mul,mul_sum]
  rw [Finset.sum_comm]

lemma Bare.marked_int (h : Bare d q μ) (s : Bool) (w : Weight) (k : ℕ) :
    IntegrableOn (fun x => marked s w x * density d k x) (config q k) := by
  rw [marked_spread]
  exact integrable_finsetSum _ fun i _ => h.slot_int (i,s) w

lemma Bare.marked2_int (h : Bare d q μ) (s t : Bool) (w u : Weight) (k : ℕ) :
    IntegrableOn (fun x => marked s w x * marked t u x * density d k x) (config q k) := by
  rw [marked2_spread]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => h.slots_int (i,s) (j,t) w u

lemma Bare.single (h : Bare d q μ) (s : Bool) (w : Weight) (k : ℕ) :
    (∫ x in config q k, marked s w x * density d k x) =
      (k:ℂ) * ∫ a, mon q (k-plus s) (k-minus s) a * Vertex w s a ∂μ := by
  rw [marked_spread, integral_finsetSum _ (fun i _ => h.slot_int (i,s) w)]
  simp [h.slot]

private lemma no_diag {k : ℕ} (l : Marks k) (w u : Weight)
    (hw : Disjoint (Function.support w) (Function.support u)) (x : Positions k) :
    slot l w x * slot l u x = 0 := by
  by_cases he : w (x l) = 0
  · simp [slot, he, signed]
  · have hu : u (x l) = 0 := by
      by_contra hu
      exact Set.disjoint_left.mp hw he hu
    simp [slot, hu, signed]

private lemma sum_distinct {k : ℕ} (i : Fin k) (s t : Bool) (C : ℂ) :
    (∑ j : Fin k, if (j,t) = (i,s) then 0 else C) =
      ((k - if s = t then 1 else 0 : ℕ) : ℂ) * C := by
  by_cases h : s = t
  · subst t
    simp only [Prod.mk.injEq, and_true, ↓reduceIte]
    rw [sum_ite]
    have hf : univ.filter (fun j => ¬j = i) = univ.erase i := by ext j; simp
    rw [hf, sum_const_zero, zero_add,sum_const,card_erase_of_mem (mem_univ i)]
    simp
  · simp [h,Ne.symm h]

lemma Bare.double (h : Bare d q μ) (s t : Bool) (w u : Weight)
    (hw : Disjoint (Function.support w) (Function.support u)) (k : ℕ) :
    (∫ x in config q k, marked s w x * marked t u x * density d k x) =
      (k:ℂ) * (((k - if s = t then 1 else 0 : ℕ) : ℂ) *
        ∫ a, mon q (k-(plus s+plus t)) (k-(minus s+minus t)) a *
          (Vertex w s a * Vertex u t a) ∂μ) := by
  let C := ∫ a, mon q (k-(plus s+plus t)) (k-(minus s+minus t)) a *
          (Vertex w s a * Vertex u t a) ∂μ
  have hi (i : Fin k) :
      (∫ x in config q k, ∑ j, Plasma.slot (i,s) w x * Plasma.slot (j,t) u x * density d k x) =
      ((k - if s = t then 1 else 0 : ℕ) : ℂ) * C := by
    rw [integral_finsetSum _ (fun j _ => h.slots_int (i,s) (j,t) w u), ← sum_distinct i s t C]
    apply sum_congr rfl
    intro j _
    split
    · rename_i he
      rw [he]
      simp [no_diag _ w u hw]
    · rename_i he
      exact h.slots (i,s) (j,t) he w u
  rw [marked2_spread, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => h.slots_int (i,s) (j,t) w u))]
  simp_rw [hi]
  simp [C]

end Debye.Plasma
