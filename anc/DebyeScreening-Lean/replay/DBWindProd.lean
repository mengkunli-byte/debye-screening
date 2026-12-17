import DBWindQuilt
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Pins
open RealBox
variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] {I J : Finset ι}
  {A B : RealBox ι} {F G : (ι → ℝ) → ℝ}

def gate (p : ι) (F : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  {x : ι → ℝ | x p ∈ Set.Ioc 0 (2*Real.pi)}.indicator F

omit [DecidableEq ι] [Fintype ι] in
lemma TestOn.gate {p : ι} (h : TestOn F I) (hp : p ∈ I) : TestOn (Pins.gate p F) I := by
  refine ⟨h.me.indicator ((measurable_pi_apply p) measurableSet_Ioc),?_,?_,?_⟩
  · intro x
    exact Set.indicator_nonneg (by exact fun _ _ => h.lo _) _
  · intro x
    unfold Pins.gate
    rw [Set.indicator_apply]
    split
    · exact h.hi x
    exact zero_le_one
  intro x y he
  simp only [Pins.gate,Set.indicator_apply,Set.mem_ofPred_eq,he _ hp,h.same x y he]

def windBill (B : RealBox ι) (I J : Finset ι) (F : (ι → ℝ) → ℝ) :=
  (∫ u,B.weight (put I u) * F (put I u)) / fibre B (I \ J) 0

lemma windBill_nonneg (h : Admits B I) (ha : ∀ i,0≤B.activity i) (J : Finset ι)
    (hp : TestOn F I) : 0 ≤ windBill B I J F :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (hp.lo _))
    ((h.mono sdiff_subset).pos ha _).le

lemma windBill_eq (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i) (J : Finset ι)
    (F : (ι → ℝ) → ℝ) : windBill B I J F = probe B I F / rat B I J := by
  unfold windBill probe rat
  rw [div_div_div_cancel_right₀ (h.pos ha 0).ne']


namespace Quilt
variable (Q : Quilt ι κ)


variable (f : κ → (ι → ℝ) → ℝ)

def gated (i : κ) := gate (Q.p i) (f i)

omit [Fintype ι] in
lemma gate_eq : Q.wind.chartEq (fun x => ∏ i,f i x) (fun x => ∏ i,Q.gated f i x) := by
  intro v
  by_cases hv : v ∈ Q.wind.chart
  · rw [Set.indicator_of_mem hv]
    apply prod_congr rfl
    intro i _
    exact Set.indicator_of_mem (by
      change put Q.S v (Q.p i) ∈ Set.Ioc _ _
      rw [put_mem _ (Q.mem (Q.core i))]
      exact hv i) _
  rw [Set.indicator_of_notMem hv]
  unfold Winding.chart at hv
  simp only [Set.mem_ofPred_eq,not_forall] at hv
  obtain ⟨i,hi⟩ := hv
  apply prod_eq_zero (mem_univ i)
  exact Set.indicator_of_notMem (by
    change put Q.S v (Q.p i) ∉ Set.Ioc _ _
    rw [put_mem _ (Q.mem (Q.core i))]
    exact hi) _

lemma fees (h : A.Grounded) (ha : ∀ i,0 ≤ A.activity i)
    (hs : Islands A univ univ Q.D) (ht : ∀ i,TestOn (f i) (Q.T i)) :
    (∫ x,A.weight x * ∏ i,Q.gated f i x) / fibre A Q.Sᶜ 0 =
      ∏ i,windBill A (Q.D i) (Q.T i) (Q.gated f i) := by
  have hm := admits_all h univ
  have hg i (_:i∈univ) : TestOn (Q.gated f i) (Q.D i) :=
    ((ht i).gate (Q.core i)).mono (Q.inner i)
  have he : (∫ x,A.weight x * ∏ i,Q.gated f i x) / fibre A Q.Sᶜ 0 =
      probe A univ (fun x => ∏ i,Q.gated f i x) / rat A univ Q.S := by
    rw [probe_all,A.eval,rat_all,div_div_div_cancel_right₀ (A.Z_pos h).ne']
  rw [he,hs.probe_prod hg hm ha,S,hs.rat_prod (fun i _ => Q.inner i) hm ha,← prod_div_distrib]
  exact prod_congr rfl fun i _ => (windBill_eq (admits_all h _) ha _ _).symm

end Quilt
end Debye.Pins
