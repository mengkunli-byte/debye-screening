import DBMeshTransfer

/-! Real covariance bounds imply the complex version with one fixed
factor of four, independent of the number and nature of local probes. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye

variable {μ : Law} {q r : Square} {F G : Sample → ℂ}

theorem box_obs_le (q : Square) :
    obsSpace (boxLocal q) ≤ (inferInstance : MeasurableSpace Sample) :=
  iSup_le fun i => (measurable_eval (i : Test)).comap_le

theorem IsLocal.meas (hF : IsLocal q F) : Measurable F :=
  Measurable.mono hF (box_obs_le q) le_rfl

theorem box_obs_eval (q : Square) (i : {f : Test // Test.localTo f q}) :
    Measurable[obsSpace (boxLocal q)] (boxLocal q i) :=
  measurable_iff_comap_le.mpr (le_iSup (fun j => MeasurableSpace.comap (boxLocal q j) Real.measurableSpace) i)

theorem int_re {H : Sample → ℂ} (h : Integrable H μ) :
    (∫ a, H a ∂μ).re = (∫ a, (H a).re ∂μ) := (integral_re h).symm

theorem int_im {H : Sample → ℂ} (h : Integrable H μ) :
    (∫ a, H a ∂μ).im = (∫ a, (H a).im ∂μ) := (integral_im h).symm

theorem OnBoxes.complex [IsProbabilityMeasure μ] {B M N : ℝ} (h : OnBoxes μ q r B)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (hf : IsLocal q F) (hg : IsLocal r G)
    (hF : ∀ a, ‖F a‖ ≤ M) (hG : ∀ a, ‖G a‖ ≤ N) :
    ‖ccov μ F G‖ ≤ 4*B*M*N := by
  have hi : Integrable F μ := (integrable_const M).mono' hf.meas.aestronglyMeasurable
      (ae_of_all _ hF)
  have hj : Integrable G μ := (integrable_const N).mono' hg.meas.aestronglyMeasurable
      (ae_of_all _ hG)
  have hij := hi.mul_bdd hj.aestronglyMeasurable (ae_of_all _ hG)
  let a := fun x => (F x).re
  let b := fun x => (F x).im
  let c := fun x => (G x).re
  let d := fun x => (G x).im
  have ha : Measurable[obsSpace (boxLocal q)] a := Complex.continuous_re.measurable.comp hf
  have hb : Measurable[obsSpace (boxLocal q)] b := Complex.continuous_im.measurable.comp hf
  have hc : Measurable[obsSpace (boxLocal r)] c := Complex.continuous_re.measurable.comp hg
  have hd : Measurable[obsSpace (boxLocal r)] d := Complex.continuous_im.measurable.comp hg
  have a0 : ∀ x, |a x| ≤ M := fun x => (Complex.abs_re_le_norm _).trans (hF x)
  have b0 : ∀ x, |b x| ≤ M := fun x => (Complex.abs_im_le_norm _).trans (hF x)
  have c0 : ∀ x, |c x| ≤ N := fun x => (Complex.abs_re_le_norm _).trans (hG x)
  have d0 : ∀ x, |d x| ≤ N := fun x => (Complex.abs_im_le_norm _).trans (hG x)
  have ai : Integrable a μ := hi.re
  have bi : Integrable b μ := hi.im
  have ci : Integrable c μ := hj.re
  have di : Integrable d μ := hj.im
  have cb : ∀ᵐ x ∂μ, ‖c x‖ ≤ N := ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact c0 x)
  have db : ∀ᵐ x ∂μ, ‖d x‖ ≤ N := ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact d0 x)
  have Hre : (ccov μ F G).re = covar μ a c - covar μ b d := by
    rw [ccov,Complex.sub_re, int_re hij, Complex.mul_re, int_re hi, int_re hj, int_im hi, int_im hj]
    simp only [Complex.mul_re]
    rw [integral_sub (ai.mul_bdd ci.aestronglyMeasurable cb) (bi.mul_bdd di.aestronglyMeasurable db)]
    unfold covar a b c d
    ring
  have Him : (ccov μ F G).im = covar μ a d + covar μ b c := by
    rw [ccov,Complex.sub_im, int_im hij, Complex.mul_im, int_re hi, int_re hj, int_im hi, int_im hj]
    simp only [Complex.mul_im]
    rw [integral_add (ai.mul_bdd di.aestronglyMeasurable db) (bi.mul_bdd ci.aestronglyMeasurable cb)]
    unfold covar a b c d
    ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Hre,Him]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  linarith only [h a c M N hm hn ha hc a0 c0, h b d M N hm hn hb hd b0 d0,
    h a d M N hm hn ha hd a0 d0, h b c M N hm hn hb hc b0 c0]

theorem observable_of_boxes [IsProbabilityMeasure μ] {c C : ℝ} (hC : 0 < C)
    (h : ∀ (q r : Square) (D : ℝ), UnitPair q r D →
      OnBoxes μ q r (C * Real.exp (-c*D))) : ObservableDecay μ c := by
  refine ⟨4*C,by positivity,?_⟩
  intro q r D hd F G M N hm hn hf hg hF hG
  simpa only [mul_assoc] using (h q r D hd).complex hm hn hf hg hF hG

end Debye
