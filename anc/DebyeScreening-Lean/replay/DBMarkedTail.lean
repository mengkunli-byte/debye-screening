import DBTile
import DBColors
import DBMarked
import DBPassage

/-!
# The detector and wrong-label estimate under the actual marked law

Positive association is applied to the real field marginal only. In
particular no order of the set of open bonds enters this argument.
-/
noncomputable section
open MeasureTheory Finset
namespace Debye.Cross
open RealBox

variable {Ω ι : Type*} [MeasurableSpace Ω] [Preorder Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n L : ℕ} {C T : ℝ} {U : Ω → ι → ℝ} {J : Cell → Finset ι}

def dose (n : ℕ) (T : ℝ) (J : Cell → Finset ι) (L : ℕ) (U : Ω → ι → ℝ) (ω : Ω) :=
  total n (detector T) (avg J L (U ω))

omit [IsProbabilityMeasure μ] in
lemma Chi.dose_meas (h : Chi μ U C) (n : ℕ) (T : ℝ) (J : Cell → Finset ι) (L : ℕ) :
    Measurable (dose n T J L U) :=
  total_meas n T (M:=fun ω => avg J L (U ω))
    (fun x _ => (Finset.measurable_sum (J x) fun i _ => h.measurable i).div_const _)

lemma Chi.detector_bound (h : Chi μ U C) (ht : Tile n L J)
    (hχ : C/L ≤ 1/4) (ha : PosAssoc μ) (hT : 1 ≤ 2*T) :
    μ.real {ω | mass n / 2 ≤ dose n T J L U ω} ≤ 16*(C/L)/mass n := by
  let M := fun ω => avg J L (U ω)
  have hm : ∀ x ∈ square n, Measurable (fun ω => M ω x) :=
    fun x _ => (Finset.measurable_sum (J x) fun i _ => h.measurable i).div_const _
  have hl : ∀ x ∈ square n, MemLp (fun ω => M ω x) 2 μ := by
    intro x _
    have hl := (memLp_finsetSum (J x) (fun i _ => h.lp i)).const_mul ((L:ℝ)⁻¹)
    simpa only [M,avg,div_eq_inv_mul] using hl
  have ho : ∀ x ∈ square n, Monotone (fun ω => M ω x) :=
    fun x _ _ _ hω =>
      div_le_div_of_nonneg_right (sum_le_sum fun i _ => h.mono i hω) (by positivity)
  have hu : ∀ x ∈ square n, (∫ ω, M ω x * M ω x ∂μ) ≤ 1/4 := by
    intro x hx
    simp only [M,avg,← sq]
    apply (h.block _ ht.pos).trans
    rw [ht.size x hx]
    have hL : (0:ℝ) < L := by exact_mod_cast ht.pos
    exact le_trans (le_of_eq (show C*L/(L:ℝ)^2 = C/L by field_simp)) hχ
  have hx := centered (μ:=μ) (total_lp n T hm)
  exact cheby (X:=dose n T J L U) (mass_pos n) (total_average hT hm hl hu)
    (measurableSet_le measurable_const (h.dose_meas n T J L))
    hx.1 (hx.2.le.trans ((total_newman ha hm hl ho T).trans (h.block_sum ht)))

variable {d R : ℕ} (B : RealBox (Grid.Site d)) {o x : Cell}
    {a b : Grid.Site d → ℝ} {D p : ℝ}

def FieldChi (B : RealBox (Grid.Site d)) (C : ℝ) :=
  ∀ I : Finset (Grid.Site d), (∫ v, (∑ i ∈ I, v i)^2 ∂B.law) ≤ C*I.card

lemma field_chi (h : B.Grounded) (hχ : FieldChi B C) :
    Chi B.law (fun v => v) C :=
  ⟨measurable_pi_apply,fun _ _ _ hx => hx _, B.coord_L2 h,hχ⟩

/-- The complete finite-grid conclusion, conditional on a susceptibility
inequality and joint sparsity, *not* on an exponential connection estimate. -/
theorem marked_plateau (h : B.Grounded) (hb : B.bonds ⊆ Grid.bonds d)
    (hχ : FieldChi B C) {J : Cell → Finset (Grid.Site d)} (ht : Tile n L J)
    (hC : C/L ≤ 1/4) (hT : 1 ≤ 2*T) (hn : 0 < n)
    {E : Mark (Grid.Site d) → Finset Cell} {K : Mark (Grid.Site d) → Cell → ℤ}
    (hp : Sparse B.marked E p) (hr : Rate p) (hE : ∀ ω, E ω ⊆ square n)
    (hc : ∀ ω, Calibrated n (E ω) T (avg J L ω.1) (K ω))
    (hk : ∀ ω, Trigger o R n (E ω) (K ω) ω.2)
    (hp' : Protected o R n x D a b) :
    B.probConnect a b ≤ Real.exp (-D)+Real.exp (-(n:ℝ)/8)+16*(C/L)/mass n := by
  have := B.marked_prob h
  have := B.prob h
  let F := {v | mass n/2 ≤ dose n T J L (fun v => v) v}
  let U := {ω | localEvent x D (E ω)}
  let W := {ω | areaFail n (E ω)}
  have hg := field_chi B h hχ
  have hm : MeasurableSet F := measurableSet_le measurable_const (hg.dose_meas n T J L)
  have hx : B.reach a b ⊆ U ∪ W ∪ (Prod.fst ⁻¹' F) := by
    intro ω hω
    by_cases hw : ω ∈ W
    · exact Or.inl (Or.inr hw)
    by_cases hz : ω.1 ∈ F
    · exact Or.inr hz
    exact Or.inl (Or.inl ((hc ω).localize hn hw (detector_nn T) (fun _ => detector_on hT)
      (lt_of_not_ge hz) (hp'.passage (hω.1.trans hb) hω.2 (hk ω))))
  rw [← B.marked_connection a b h]
  apply (measureReal_mono hx (measure_ne_top B.marked _)).trans
  apply (measureReal_union_le _ _).trans
  refine add_le_add ((measureReal_union_le _ _).trans
    (add_le_add (hp.local_bound hr hE x D) (hp.area hr hn hE))) ?_
  rw [measureReal_def,← Measure.map_apply measurable_fst hm,B.marked_fst h]
  exact hg.detector_bound ht hC (B.assoc h) hT

end Debye.Cross
