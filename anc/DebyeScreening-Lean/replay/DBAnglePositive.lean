import DBAngleDomains
import Mathlib.Analysis.Complex.Order

/-! Real nonnegative signed moments for each wall. The complex order used
below is the closed ray [0,+∞) in ℂ, not the order of real parts. -/
open MeasureTheory Filter Topology Finset
open scoped ComplexOrder
noncomputable section
namespace Debye
open Angular Grid Contour
variable {d z ε : ℝ} {Q : Square} {ν : Family} {Z : Partitions} {k : ℕ}
    {b : Wall} {ρ : Law} {w : Fin k → Weight}

lemma GaussianBox.sign_positive {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Probe → ℝ} (hg : GaussianBox b Q d μ X) (he : 0 < ε)
    (s : Fin k → Bool) (hw : ∀ i,Marks.Positive (w i)) :
    0 ≤ ∫ a,vertexProd s w a ∂cutLaw Q d ε μ X := by
  rw [hg.circle_prod he]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_cores Q ε k] with y hy
  change 0 ≤ markedWeight s w y * circleKernel μ X d ε s y
  rw [pos_weight hw]
  refine mul_nonneg (Complex.zero_le_real.mpr (prod_nonneg fun i _ => (hw i _).2)) ?_
  rw [circleKernel]
  refine smul_nonneg (by positivity) ?_
  obtain ⟨W,_,hW⟩ := hg.2.2.2 _ (Contour.probes y ε) (fun i => Grid.charge (s i))
  rw [angle he hy] at hW
  refine le_trans ?_ hW.ge
  refine mul_nonneg (Complex.zero_le_real.mpr (Real.exp_pos _).le) ?_
  split
  · exact zero_le_one
  by_cases hn : (∑ i,Grid.charge (s i)) = 0
  · rw [hn,angleChar_zero];exact zero_le_one
  rw [angle_sum s hn]

lemma FiniteLaw.bare_positive (h : FiniteLaw d 0 b Q ρ 1) (hd : 0<d) (hd1 : d<1)
    (s : Fin k → Bool) (hw : ∀ i,Marks.Positive (w i)) :
    0 ≤ ∫a,vertexProd s w a ∂ρ := by
  obtain ⟨Ω,m,μ,X,V,hg,hv,rfl⟩ := expose h
  have hc := hg.mixed_cut hv (hg.cut_uniform hd hd1) 0 _ Fin.elim0 Fin.elim0 s w (.inl rfl)
  simp only [charMixed,probeMix,univ_eq_empty,sum_empty,phase_zero,one_mul] at hc
  exact ge_of_tendsto hc (Eventually.of_forall fun i => hg.sign_positive (smallRadius_pos i) s hw)

lemma FiniteLaw.power_positive (h : FiniteLaw d 0 b Q ρ 1)
    (hd : 0<d) (hd1 : d<1) (hz : 0 ≤ z)
    (s : Fin k → Bool) (hw : ∀ i,Marks.Positive (w i)) {v : Weight}
    (hv : Marks.Positive v) (n : ℕ) :
    0 ≤ ∫a,prodPower (m:=0) Fin.elim0 Fin.elim0 s w z v n a ∂ρ := by
  have := h.normalized.2
  induction n generalizing k with
  | zero =>
    simpa only [prodPower,pow_zero,one_smul,probeMix,univ_eq_empty,sum_empty,phase_zero,one_mul]
      using h.bare_positive hd hd1 s hw
  | succ n ih =>
    rw [prodPower_integral _ _ _ _ _ _ (h.hasExp hd hd1)]
    have hpos : ∀ i, Marks.Positive ((Fin.cons v w : Fin (k+1) → Weight) i) := by
      intro i
      cases i using Fin.cases with
      | zero => simpa using hv
      | succ i => simpa using hw i
    exact smul_nonneg (by positivity) (add_nonneg (ih _ hpos) (ih _ hpos))

theorem FiniteLaw.tilt_positive (h : FiniteLaw d 0 b Q ρ 1)
    (hd : 0<d) (hd1 : d<1) (hz : 0 ≤ z)
    (s : Fin k → Bool) (hw : ∀ i,Marks.Positive (w i)) {v : Weight}
    (hv : Marks.Positive v) :
    0 ≤ ∫a,vertexProd s w a ∂ρ.tilted (perturbVertex z v) := by
  have := h.normalized.2
  have hi := h.hasExp hd hd1
  obtain ⟨_,hm⟩ := mix_cost (m:=0) Fin.elim0 Fin.elim0 s w z v ((hasVertexExp_const ρ).mpr hi)
  have hI := hm.exists.choose_spec.1
  have ht := tilted_mixed (m:=0) Fin.elim0 Fin.elim0 s w z v ρ
  unfold charMixed at ht
  have hP : probeMix (l:=0) Fin.elim0 Fin.elim0 s w = vertexProd s w := by
    ext; simp [probeMix]
  rw [←hP,ht,←ExpTilt.tsum_terms (measurable_probeMix ..) (perturbVertex_meas ..) hI]
  refine smul_nonneg (inv_nonneg.mpr (integral_nonneg fun _ => (Real.exp_pos _).le)) ?_
  apply tsum_nonneg
  intro n
  rw [ExpTilt.integral_term]
  exact smul_nonneg (by positivity) (h.power_positive hd hd1 hz s hw hv n)

theorem finiteFamily.positive (hf : finiteFamily d z ν Z)
    (hd : 0<d) (hd1 : d<1) (hz : 0<z)
    (s : Fin k → Bool) (w : Fin k → Weight) (hw : ∀ i,Marks.Positive (w i))
    (Q : Square) (b : Wall) : 0 ≤ Marks.mean s w (ν b Q) ∧
      (∫ a,vertexProd s w a ∂ν b Q) = (Marks.mean s w (ν b Q) : ℂ) := by
  have := (hf b Q).normalized.2
  have hne : 0 ≤ ∫ a,vertexProd s w a ∂ν b Q := by
    obtain ⟨ρ,h,_,_,e⟩ := (hf b Q).raw
    rw [e]
    exact h.tilt_positive hd hd1 hz.le s hw (Drive.win Q)
  rw [mean_re ((hf b Q).hasExp hd hd1)]
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp hne
  exact ⟨hr,Complex.ext rfl hi.symm⟩

end Debye
