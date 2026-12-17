import DBBondLocal

/-!
# Removing the marks from the sparse-set input

The tests left under the field integral are bounded and invariant under
a common period shift. For separated cells no independence of field
restrictions is presumed. Only the *conditional* bond law factors.
-/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Debye.Cross
open RealBox

variable {d n R L : ℕ} (B : RealBox (Grid.Site d)) {o x : Cell}
    {T : ℝ} {J : Cell → Finset (Grid.Site d)}

lemma avg_field (J : Cell → Finset (Grid.Site d)) (L : ℕ) (x : Cell) :
    Measurable (fun v : Grid.Heights d => avg J L v x) :=
  (Finset.measurable_sum (J x) (fun i _ => measurable_pi_apply i)).div_const _

lemma lift_meas : Measurable (liftAt J L T x) := by
  refine Measurable.of_eval fun i => (measurable_pi_apply i).sub ?_
  exact ((measurable_of_countable (fun k : ℤ => (k:ℝ))).comp
    ((wind_meas T).comp (avg_field J L x))).const_mul _

lemma offset_meas :
    MeasurableSet {v : Grid.Heights d | Offset n T (avg J L v) x} := by
  simp only [Offset,Set.ofPred_or]
  apply MeasurableSet.union
  · exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((principal_meas T).comp (avg_field J L x)))
  · simp only [Set.ofPred_exists,Set.ofPred_and]
    apply MeasurableSet.iUnion
    intro y
    by_cases hy : y ∈ square n ∧ Edge x y
    · simp only [hy.1,hy.2,Set.ofPred_true,Set.univ_inter]
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
        ((avg_field J L x).sub (avg_field J L y)))
    rcases not_and_or.mp hy with h|h <;> simp [h]

lemma watch_meas : Measurable (watch B o R n J L T x) := by
  refine Measurable.ite offset_meas measurable_const ?_
  exact Bond.eval_meas (Q:=fun v => B.edgeProb (liftAt J L T x v))
    (f:=fun _ s => if LocalLong o R x s then 1 else 0)
    (fun e => (B.edgeProb_cont e).measurable.comp lift_meas)
    (fun _ => measurable_const) _

lemma avg_shift (ht : Tile n L J) (hx : x ∈ square n) (v : Grid.Heights d) (z : ℝ) :
    avg J L (fun i => v i + z) x = avg J L v x + z := by
  have h : (0:ℝ) < L := by exact_mod_cast ht.pos
  simp only [avg,sum_add_distrib,sum_const,nsmul_eq_mul,ht.size x hx,add_div]
  field_simp

lemma watch_shift (hT : 0 < T) (ht : Tile n L J) (hx : x ∈ square n)
    (v : Grid.Heights d) (k : ℤ) :
    watch B o R n J L T x (fun i => v i + 8*T*k) = watch B o R n J L T x v := by
  let v' := fun i => v i+8*T*k
  have ho : Offset n T (avg J L v') x ↔ Offset n T (avg J L v) x := by
    unfold Offset v'
    rw [avg_shift ht hx,principal_shift hT]
    refine or_congr Iff.rfl ?_
    refine exists_congr fun y => and_congr_right fun hy => ?_
    rw [avg_shift ht hy,add_sub_add_right_eq_sub]
  have hl : liftAt J L T x v' = liftAt J L T x v := by
    ext i
    unfold liftAt v'
    rw [avg_shift ht hx,wind_shift hT]
    push_cast
    ring
  change watch B o R n J L T x v' = _
  simp only [watch,hl,ho]

def Apart (F : Finset Cell) := ∀ x ∈ F, ∀ y ∈ F, x ≠ y → far x y

variable {F : Finset Cell}

lemma checked_local (v : Grid.Heights d) {S : Finset (Grid.Site d × Grid.Site d)}
    (hs : S ⊆ B.bonds) (x : Cell) :
    checked o R n J L T x v (S ∩ bondWindow B o R x) =
    checked o R n J L T x v S := by
  have he : x ∈ alarm o R n J L T (v,S ∩ bondWindow B o R x) ↔ x ∈ alarm o R n J L T (v,S) := by
    rw [alarm,mem_filter,alarm,mem_filter]
    simp only [label,← local_bondWindow (o:=o) (R:=R) (x:=x) B hs]
  simp only [checked,he]

lemma conditional_watch (h : B.Grounded) (hR : 0 < R)
    (hF : F ⊆ square n) (ha : Apart F) (v : Grid.Heights d) :
    (∑ S ∈ B.bonds.powerset, B.bondProb S v *
       ({ω | F ⊆ alarm o R n J L T ω}.indicator (1 : Mark (Grid.Site d) → ℝ) (v,S))) ≤
      ∏ x ∈ F, watch B o R n J L T x v := by
  let f := fun x => checked o R n J L T x v
  have eq (S) (hs : S ∈ B.bonds.powerset) :
      {ω | F ⊆ alarm o R n J L T ω}.indicator (1 : Mark (Grid.Site d) → ℝ) (v,S) =
       ∏ x ∈ F, f x (S ∩ bondWindow B o R x) := by
    simp only [f,checked_local B v (mem_powerset.mp hs)]
    by_cases he : F ⊆ alarm o R n J L T (v,S)
    · rw [Set.indicator_of_mem he]
      exact (prod_eq_one (fun i hi => ite_eq_left (he hi))).symm
    · rw [Set.indicator_of_notMem he]
      obtain ⟨i,hi,hh⟩ := not_subset.mp he
      exact (prod_eq_zero hi (ite_eq_right hh)).symm
  have hd : ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
      Disjoint (bondWindow B o R x) (bondWindow B o R y) :=
    fun x hx y hy hxy => no_overlap B o R hR (ha x hx y hy hxy)
  refine le_trans (le_of_eq (show _ = Bond.eval (B.edgeProb v) B.bonds
      (fun S => ∏ x ∈ F, f x (S ∩ bondWindow B o R x)) from ?_)) ?_
  · exact sum_congr rfl fun s hs => by rw [eq s hs, B.edgeProb_mass]
  · have hq := Bond.factor (B.edgeProb v) B.bonds F (bondWindow B o R) f (fun _ _ => filter_subset _ _) hd
    refine le_trans (le_of_eq (show _ = ∏ x ∈ F, Bond.eval (B.edgeProb v) (bondWindow B o R x) (f x) from ?_)) ?_
    · refine Eq.trans ?_ hq
      congr 1
      funext S
      apply prod_congr rfl
      intro i _
      congr 3
      exact Subsingleton.elim _ _
    apply prod_le_prod₀
    · intro i _
      exact (Bond.eval_bounds (B.edgeProb_bounds h v) _ (f:=f i)
        (by intro s; unfold f checked; split <;> norm_num)).1
    exact fun _ hi => checked_le B h (hF hi) v

lemma watch_integrable (h : B.Grounded) :
    Integrable (fun v => ∏ x ∈ F, watch B o R n J L T x v) B.law := by
  have := B.prob h
  refine (integrable_const (1:ℝ)).mono'
    (Finset.measurable_prod F (fun _ _ => watch_meas B)).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_nonneg (prod_nonneg fun i _ => (watch_range B h v).1)]
  exact prod_le_one₀ (fun i _ => (watch_range B h v).1) (fun i _ => (watch_range B h v).2)

theorem watch_upper (h : B.Grounded) (hR : 0 < R)
    (hF : F ⊆ square n) (ha : Apart F) :
    B.marked.real {ω | F ⊆ alarm o R n J L T ω} ≤
      ∫ v, ∏ x ∈ F, watch B o R n J L T x v ∂B.law := by
  let A := {ω | F ⊆ alarm o R n J L T ω}
  have hm : MeasurableSet A :=
    test_of_sites alarm_sub (fun _ hx => alarm_meas hx) (fun I => F ⊆ I)
  have hi (ω) : |A.indicator (1 : Mark (Grid.Site d) → ℝ) ω| ≤ 1 := by
    simp only [Set.indicator_apply, Pi.one_apply]; split <;> norm_num
  rw [← integral_indicator_one hm,B.marked_integral h (measurable_one.indicator hm) hi]
  refine integral_mono_of_nonneg ?_ (watch_integrable B h)
    (ae_of_all _ (conditional_watch B h hR hF ha))
  refine ae_of_all _ fun v => sum_nonneg fun s _ => mul_nonneg (B.bondProb_pos s h v) ?_
  simp only [Set.indicator_apply,Pi.one_apply]; split <;> norm_num

end Debye.Cross
