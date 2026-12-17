import DBRatioIsing

/-! Folding all orthants onto the closed positive cone. The half weights
at zero make the partition of unity exact even on coordinate planes. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Spin
variable {ι : Type} [Fintype ι]

def halfAxis (x : ℝ) : ℝ := if 0 < x then 1 else if x=0 then 1/2 else 0

def orient (x : ι → ℝ) := ∏ i,halfAxis (x i)

lemma orient_nn (x : ι → ℝ) : 0 ≤ orient x := by
  apply prod_nonneg
  intro i _
  unfold halfAxis
  split_ifs <;> norm_num

lemma orient_cut {x : ι → ℝ} (h : ¬0 ≤ x) : orient x = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  change ¬ (0:ℝ) ≤ x i at hi
  apply prod_eq_zero (mem_univ i)
  simp [halfAxis,not_lt_of_ge (not_le.mp hi).le,(not_le.mp hi).ne]

lemma orient_pair (x y : ι → ℝ) :
    orient x * orient y = orient (x ⊔ y) * orient (x ⊓ y) := by
  simp only [orient, ← prod_mul_distrib,Pi.sup_apply,Pi.inf_apply]
  apply prod_congr rfl
  intro i _
  rcases le_total (x i) (y i) with h|h
  · rw [sup_eq_right.mpr h,inf_eq_left.mpr h,mul_comm]
  · rw [sup_eq_left.mpr h,inf_eq_right.mpr h]

lemma orient_sum (x : ι → ℝ) : (∑ s : Signs ι,orient (spin s x)) = 1 := by
  have h (t : ℝ) : (∑ b : Bool,halfAxis (val b * t)) = 1 := by
    rw [Fintype.sum_bool]
    rcases lt_trichotomy 0 t with ht|ht|ht
    · simp [halfAxis,val,ht,ht.ne',not_lt_of_ge ht.le]
    · norm_num [←ht,val,halfAxis]
    · simp [halfAxis,val,ht,ht.ne,not_lt_of_ge ht.le]
  unfold orient spin
  rw [← Fintype.prod_sum (fun i b => halfAxis (val b*x i))]
  simp only [h,prod_const_one]

lemma orient_le (x : ι → ℝ) : orient x ≤ 1 := by
  rw [← orient_sum x]
  have hx : spin (fun _ => false) x = x := by funext i; simp [spin,val]
  exact (congrArg orient hx).symm.trans_le (single_le_sum
    (f:=fun s => orient (spin s x)) (fun _ _ => orient_nn _) (mem_univ _))

lemma orient_meas : Measurable (orient (ι:=ι)) := by
  have h : Measurable halfAxis :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
        measurable_const measurable_const)
  exact Finset.measurable_prod _ fun i _ => h.comp (measurable_pi_apply i)

def flip (b : Bool) : ℝ ≃ᵐ ℝ := if b then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ
def reflect (s : Signs ι) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.piCongrRight (fun i => flip (s i))

omit [Fintype ι] in
lemma reflect_eq (s : Signs ι) (x : ι → ℝ) : reflect s x = spin s x := by
  funext i
  change flip (s i) (x i) = val (s i) * x i
  cases s i <;> simp [flip,val]

lemma reflect_pres (s : Signs ι) : MeasurePreserving (reflect s) := by
  refine volume_preserving_pi (f:=fun i => (flip (s i) : ℝ → ℝ)) (fun i => ?_)
  cases s i
  · exact MeasurePreserving.id volume
  · exact Measure.measurePreserving_neg volume

lemma mul_orient {F : (ι → ℝ) → ℝ} (h : Integrable F) (s : Signs ι) :
    Integrable (fun x => orient x * F (spin s x)) := by
  have ht := ((reflect_pres s).integrable_comp_emb (reflect s).measurableEmbedding).mpr h
  simp only [Function.comp_def,reflect_eq] at ht
  apply ht.mono (orient_meas.aestronglyMeasurable.mul ht.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (orient x),abs_of_nonneg (orient_nn x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (orient_le x)

omit [Fintype ι] in
lemma spin_twice (s : Signs ι) (x : ι → ℝ) : spin s (spin s x) = x := by
  funext i
  simp only [spin,←mul_assoc,←sq,val_sq,one_mul]

lemma fold_int {F : (ι → ℝ) → ℝ} (h : Integrable F) :
    Integrable (fun x => orient x * ∑ s : Signs ι, F (spin s x)) ∧
    (∫ x, orient x * ∑ s : Signs ι, F (spin s x)) = ∫ x, F x := by
  have hi (s : Signs ι) : Integrable (fun x => orient (spin s x) * F x) := by
    have h₀ := ((reflect_pres s).integrable_comp_emb (reflect s).measurableEmbedding).mpr
      (mul_orient h s)
    simpa only [Function.comp_def,reflect_eq,spin_twice] using h₀
  have he (s : Signs ι) : (∫ x,orient x * F (spin s x)) = ∫ x,orient (spin s x) * F x := by
    have h₀ := ((reflect_pres s).integral_comp' (fun x => orient x * F (spin s x))).symm
    simpa only [reflect_eq,spin_twice] using h₀
  simp only [mul_sum]
  refine ⟨integrable_finsetSum _ fun s _ => mul_orient h s,?_⟩
  rw [integral_finsetSum _ (fun s _ => mul_orient h s)]
  simp_rw [he]
  rw [←integral_finsetSum _ (fun s _ => hi s)]
  simp only [←sum_mul,orient_sum,one_mul]

end Debye.Spin
