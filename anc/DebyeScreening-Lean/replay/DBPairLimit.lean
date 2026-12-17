import DBPairRiesz
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Debye.Pair

variable {μ : Law} {s t : Bool} {C c : ℝ} {q r : Square} {D : ℝ}
variable {ρ : Space → ℂ}

def dualUnit (u : ℂ) : ℂ := conj u / (‖u‖:ℂ)

lemma norm_dualUnit (u : ℂ) : ‖dualUnit u‖ ≤ 1 := by
  rw [dualUnit,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  by_cases h : ‖u‖ = 0
  · simp [h]
  · exact le_of_eq (div_self h)

lemma dual_self (u : ℂ) : dualUnit u * u = (‖u‖:ℂ) := by
  by_cases h : u = 0
  · simp [h]
  rw [dualUnit,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.mpr h))]

theorem LocalWeak.bound (hw : LocalWeak (kern μ s t) ρ)
    (hc : 0 < C) (h : Bound μ s t C c) (hd : UnitPair q r D) :
    ∀ᵐ z ∂volume.restrict (q.closed ×ˢ r.closed), ‖ρ z‖ ≤ C * Real.exp (-c*D) := by
  let K := q.closed ×ˢ r.closed
  have hk : IsCompact K := (compact q).prod (compact r)
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hk.measure_lt_top.ne
  obtain ⟨hi,ht⟩ := hw.2 K hk
  refine ae_le_of_forall_setIntegral_le hi.norm (integrable_const _) ?_
  intro S hs _
  let T := S ∩ K
  have hsub : T ⊆ K := Set.inter_subset_right
  have hm := hs.inter hk.measurableSet
  have hJ : Measurable (fun z => dualUnit (ρ z)) :=
    (Complex.continuous_conj.measurable.comp hw.1).div (hw.1.norm.complex_ofReal)
  have hl := (ht T hsub hm _ hJ (fun z => norm_dualUnit (ρ z))).norm
  simp only [dual_self,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (f := fun z => ‖ρ z‖) (by intro z; exact norm_nonneg _))] at hl
  rw [Measure.restrict_restrict hs,setIntegral_const,smul_eq_mul,mul_comm]
  apply le_of_tendsto hl
  refine (kern_bound hc h hd).filter_mono (Ultrafilter.of_le _)
    |>.mono (fun I hI => ?_)
  exact norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt (measure_mono hsub)
    hk.measure_lt_top) fun z hz => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_dualUnit (ρ z))).trans (hI z (hsub hz))

theorem LocalWeak.exact (hw : LocalWeak (kern μ s t) ρ)
    (hc : 0 < C) (h : Bound μ s t C c) (hl : Linear μ)
    (hd : UnitPair q r D) {A B : Tile} (ha : A.set ⊆ q.closed) (hb : B.set ⊆ r.closed) :
    cov μ s t (chi A) (chi B) = ∫ z in A.set ×ˢ B.set, ρ z := by
  have ht := (hw.2 _ ((compact q).prod (compact r))).2 _
    (Set.prod_mono ha hb) (A.ok.prod B.ok) (fun _ => 1) measurable_const (by simp)
  simp only [one_mul] at ht
  exact tendsto_nhds_unique tendsto_const_nhds
    (ht.congr' (((eventual_eq hc h hl hd ha hb).filter_mono (Ultrafilter.of_le _)).mono
      fun I hi => hi.symm))

end Debye.Pair
