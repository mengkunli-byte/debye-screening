import DBMacro

/-! The crossing mark is integrated out exactly. No independence between
different spatial restrictions of the underlying field is assumed. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical
namespace Debye.Cross
open RealBox Grid

variable {m N : ℕ} {b : Bool} {η : ℝ} {D F : Strip} (B : RealBox (Site m))

def band (b : Bool) (N : ℕ) (η : ℝ) (D : Strip) :=
  B.bonds.filter (fun e => D.Inside η (project b N e.1) ∧ D.Inside η (project b N e.2))

def pass (b : Bool) (N : ℕ) (η : ℝ) (D : Strip)
    (S : Finset (Site m × Site m)) : ℝ := if through b N η D S then 1 else 0

def unmark (b : Bool) (N : ℕ) (η : ℝ) (D : Strip) (v : Heights m) :=
  Bond.eval (B.edgeProb v) (band B b N η D) (pass b N η D)

lemma unmark_range (h : B.Grounded) (v : Heights m) :
    0 ≤ unmark B b N η D v ∧ unmark B b N η D v ≤ 1 :=
  Bond.eval_bounds (B.edgeProb_bounds h v) _ (fun s => by unfold pass; split <;> norm_num)

lemma unmark_meas : Measurable (unmark B b N η D) :=
  Bond.eval_meas (Q:=B.edgeProb) (f:=fun _ => pass b N η D)
    (fun e => (B.edgeProb_cont e).measurable) (fun _ => measurable_const) _

lemma unmark_local {v w : Heights m}
    (h : ∀ i, D.Inside η (project b N i) → v i = w i) :
    unmark B b N η D v = unmark B b N η D w := by
  apply bond_local
  intro e he
  have he' := (mem_filter.mp he).2
  rw [edgeProb,edgeProb,shutLog,shutLog,h _ he'.1,h _ he'.2]

lemma unmark_cut (hd : 100 ≤ D.r) :
    unmark (cutBox B b N D) b N η D = unmark B b N η D := by
  have he : band (cutBox B b N D) b N η D = band B b N η D := by
    ext e
    simp only [band,cutBox,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,rim_core hd h.2.1,rim_core hd h.2.2⟩,h.2⟩⟩
  unfold unmark
  rw [he]
  rfl

lemma band_disjoint (ha : D.Apart F) (hd : 100 ≤ D.r) (hf : 100 ≤ F.r) :
    Disjoint (band B b N η D) (band B b N η F) := by
  apply disjoint_left.mpr
  intro e he he'
  exact rim_separate ha (by omega) _ (rim_core hd (mem_filter.mp he).2.1)
    (rim_core hf (mem_filter.mp he').2.1)

lemma through_band {S : Finset (Site m × Site m)} (hs : S ⊆ B.bonds) :
    through b N η D S ↔ through b N η D (S ∩ band B b N η D) := by
  constructor
  · rintro ⟨w,l,hw,hd,hc⟩
    refine ⟨w,l,?_,hd,hc⟩
    intro i hi
    rcases hw i hi with he|he
    · exact Or.inl (mem_inter.mpr ⟨he,mem_filter.mpr ⟨hs he,hc i hi.le,hc _ hi⟩⟩)
    · exact Or.inr (mem_inter.mpr ⟨he,mem_filter.mpr ⟨hs he,hc _ hi,hc i hi.le⟩⟩)
  · rintro ⟨w,l,hw,hd,hc⟩
    refine ⟨w,l,?_,hd,hc⟩
    intro i hi
    exact (hw i hi).imp (fun he => (mem_inter.mp he).1) (fun he => (mem_inter.mp he).1)

theorem gates_integral {ι : Type} (h : B.Grounded)
    (S : Finset ι) (U : ι → Strip)
    (hj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (band B b N η (U i)) (band B b N η (U j))) :
    B.marked.real (⋂ i ∈ S, gate B b N η (U i)) =
    ∫ v, ∏ i ∈ S, unmark B b N η (U i) v ∂B.law := by
  let E := ⋂ i ∈ S, gate B b N η (U i)
  have hm : MeasurableSet E :=
    Finset.measurableSet_biInter _ (fun i _ => gate_meas _)
  have hb (ω : Mark (Site m)) : |E.indicator (1 : Mark (Site m) → ℝ) ω| ≤ 1 := by
    simp only [Set.indicator_apply,Pi.one_apply]
    split <;> norm_num
  rw [← integral_indicator_one hm,B.marked_integral h (measurable_one.indicator hm) hb]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have hh : Bond.eval (B.edgeProb v) B.bonds (fun H =>
      ∏ i ∈ S, pass b N η (U i) (H ∩ band B b N η (U i))) =
      ∏ i ∈ S, unmark B b N η (U i) v := by
    refine Eq.trans ?_ (Bond.factor (B.edgeProb v) B.bonds S (fun i => band B b N η (U i))
      (fun i => pass b N η (U i)) (fun _ _ => filter_subset _ _) hj)
    apply congrArg (Bond.eval _ _)
    funext H
    refine prod_congr rfl fun i _ => ?_
    apply congrArg (pass b N η (U i))
    ext e
    simp only [mem_inter]
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun H hH => ?_
  have ht := mem_powerset.mp hH
  rw [edgeProb_mass]
  congr 1
  simp only [E,gate,Set.indicator_apply,Set.mem_iInter,Set.mem_ofPred_eq,Pi.one_apply,ht,true_and,pass]
  by_cases he : ∀ i ∈ S, through b N η (U i) H
  · rw [ite_eq_left he]
    exact (prod_eq_one (fun i hi => ite_eq_left ((through_band B ht).mp (he i hi)))).symm
  · rw [ite_eq_right he]
    push Not at he
    obtain ⟨i,hi,hno⟩ := he
    exact (prod_eq_zero hi (ite_eq_right (fun hg => hno ((through_band B ht).mpr hg)))).symm

lemma gate_integral (h : B.Grounded) :
    B.marked.real (gate B b N η D) = ∫ v, unmark B b N η D v ∂B.law := by
  have H := gates_integral (b:=b) (N:=N) (η:=η) B h ({()} : Finset Unit)
    (fun _ => D) (fun i _ j _ h => (h (Subsingleton.elim i j)).elim)
  have he : (⋂ i ∈ ({()} : Finset Unit), gate B b N η D) = gate B b N η D := by
    ext ω
    simp only [Set.mem_iInter]
    exact ⟨fun g => g () (mem_singleton_self _), fun h _ _ => h⟩
  simp only [he,prod_singleton] at H
  exact H

end Debye.Cross
