import DBWindPins

/-! Fundamental-domain formula for a full product of winding lattices. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins.Winding
open RealBox

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] {I J S : Finset ι}
  {A B : RealBox ι} (W : Winding ι κ S)

def chart : Set (S → ℝ) := {v | ∀ i,v ⟨W.point i,W.point_in i⟩ ∈ Set.Ioc 0 (2*Real.pi)}

omit [Fintype ι] in
lemma chart_meas : MeasurableSet W.chart := by
  unfold chart
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply _)
    (measurableSet_Ioc (a:=0) (b:=2*Real.pi))

def copy (k : κ → ℤ) : Set (S → ℝ) := {v | v - W.view k ∈ W.chart}

omit [Fintype ι] [Fintype κ] in
lemma covering (v : S → ℝ) : ∃! k, v ∈ W.copy k := by
  have H (i : κ) : ∃! a : ℤ,
      v ⟨W.point i,W.point_in i⟩ - 2*Real.pi*(a:ℝ) ∈ Set.Ioc 0 (2*Real.pi) := by
    simpa only [zsmul_eq_mul, zero_add, mul_comm _ (2*Real.pi)] using
      existsUnique_sub_zsmul_mem_Ioc Real.two_pi_pos (v ⟨W.point i,W.point_in i⟩) 0
  simp only [copy,chart,Set.mem_ofPred_eq,Pi.sub_apply,view,W.read]
  exact ⟨fun i => (H i).choose,fun i => (H i).choose_spec.1,
    fun _ h => funext fun i => (H i).choose_spec.2 _ (h i)⟩

omit [Fintype ι] in
lemma fold {g G : (S → ℝ) → ℝ} (hi : Integrable g) (hn : ∀ v,0 ≤ g v)
    (hs : ∀ v, HasSum (fun k => g (v+W.view k)) (G v)) :
    (∫ v in W.chart,G v) = ∫ v,g v := by
  have hm k : MeasurableSet (W.copy k) :=
    (measurable_id.sub_const (W.view k)) W.chart_meas
  have hd : Pairwise (fun i j => Disjoint (W.copy i) (W.copy j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun v h1 h2 => hij ((W.covering v).unique h1 h2)
  have hU : (⋃ i,W.copy i) = Set.univ :=
    Set.eq_univ_of_forall fun v => Set.mem_iUnion.mpr (W.covering v).exists
  have he k : (∫ v in W.chart,g (v+W.view k)) = ∫ v in W.copy k,g v := by
    rw [← integral_indicator W.chart_meas,← integral_indicator (hm k),
      ← integral_add_right_eq_self ((W.copy k).indicator g) (W.view k)]
    congr 1
    ext v
    by_cases hv : v ∈ W.chart <;> simp [Set.indicator,copy,hv]
  apply series_integral (F:=fun k v => g (v+W.view k)) (fun _ _ => hn _)
    (fun k => ((measurePreserving_add_right volume (W.view k)).integrable_comp_of_integrable hi).integrableOn) hs
  simp_rw [he]
  have hh := hasSum_integral_iUnion hm hd (hi.integrableOn (s:=⋃ i,W.copy i))
  rwa [hU,setIntegral_univ] at hh

lemma trace (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i) (hd : Disjoint I S) :
    IntegrableOn (fun v => W.mass B I (put S v)) W.chart ∧
    (∫ v in W.chart, W.mass B I (put S v)) = fibre B (I ∪ S) 0 := by
  have H := (admits_all h _).release_zero ha hd
  have hs v : HasSum (fun k => fibre B I (put S (v+W.view k)))
      (W.mass B I (put S v)) := by
    simp_rw [map_add,W.put_view]
    exact W.series h ha hd _
  have e := (W.fold H.1 (fun v => ((admits_all h _).pos ha _).le) hs).trans H.2
  refine ⟨?_,e⟩
  by_contra hn
  rw [integral_undef hn] at e
  exact ((admits_all h _).pos ha _).ne e

lemma probe {F : (ι → ℝ) → ℝ} (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (hf : TestOn F S) (hp : ∀ x k,F (x + W.offset k) = F x) :
    (∫ v in W.chart,W.mass B Sᶜ (put S v) * F (put S v)) = ∫ x,B.weight x * F x := by
  refine (W.fold (hf.probe_int h ha).1
    (fun v => mul_nonneg ((admits_all h _).pos ha _).le (hf.lo _)) ?_).trans (hf.probe_int h ha).2
  intro v
  simp_rw [map_add,W.put_view,hp]
  exact (W.series h ha disjoint_compl_left _).mul_right _

lemma pin_order (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (hd : Disjoint (I ∪ J) S) (he : Disjoint I J) :
    fibre B (I ∪ S) 0 * W.mass B (I ∪ J) 0 ≤
      fibre B (I ∪ J ∪ S) 0 * W.mass B I 0 := by
  have hu := W.trace h ha hd
  have hv := W.trace h ha (disjoint_of_subset_left subset_union_left hd)
  rw [← hu.2,←hv.2,← integral_mul_const,← integral_mul_const]
  exact integral_mono (hv.1.mul_const _) (hu.1.mul_const _)
    (fun v => W.pin_ratio h ha hd he (put S v))

end Debye.Pins.Winding

