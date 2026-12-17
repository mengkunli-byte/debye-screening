import DBRatioWindows

/-! §7.2, complex products. The coordinates are tested on the real field;
no L-infinity assumptions enter the signed case. -/
open MeasureTheory Filter
noncomputable section
namespace Debye

def component {Ω : Type} (i : Bool) (F : Ω → ℂ) : Ω → ℝ :=
  if i then fun x => (F x).re else fun x => (F x).im

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F G : Ω → ℂ} {L : ℝ}

omit [IsFiniteMeasure μ] in
lemma component_mem (hf : Measurable F) (h : ∀ i, MemLp (component i F) 2 μ) :
    MemLp F 2 μ := by
  apply ((h true).abs.add (h false).abs).mono' hf.aestronglyMeasurable
  exact ae_of_all _ fun _ => Complex.norm_le_abs_re_add_abs_im _

theorem ccov_bound (hf : Measurable F) (hg : Measurable G)
    (hF : ∀ i, MemLp (component i F) 2 μ) (hG : ∀ i, MemLp (component i G) 2 μ)
    (hB : ∀ i j, |covar μ (component i F) (component j G)| ≤ L) :
    ‖ccov μ F G‖ ≤ 4*L := by
  have hfi := component_mem hf hF
  have hgi := component_mem hg hG
  have hi := hfi.integrable (by norm_num)
  have hj := hgi.integrable (by norm_num)
  have hij : Integrable (fun x => F x * G x) μ := hfi.integrable_mul hgi
  let a := fun x => (F x).re
  let b := fun x => (F x).im
  let c := fun x => (G x).re
  let d := fun x => (G x).im
  have ha : MemLp a 2 μ := hF true
  have hb : MemLp b 2 μ := hF false
  have hc : MemLp c 2 μ := hG true
  have hd : MemLp d 2 μ := hG false
  have h_re {H : Ω → ℂ} (h : Integrable H μ) :
      (∫ x,H x ∂μ).re = ∫ x,(H x).re ∂μ := (integral_re h).symm
  have h_im {H : Ω → ℂ} (h : Integrable H μ) :
      (∫ x,H x ∂μ).im = ∫ x,(H x).im ∂μ := (integral_im h).symm
  have Hre : (ccov μ F G).re = covar μ a c - covar μ b d := by
    rw [ccov,Complex.sub_re, h_re hij, Complex.mul_re, h_re hi,
      h_re hj, h_im hi, h_im hj]
    simp only [Complex.mul_re]
    rw [integral_sub (f:=fun x => a x * c x) (g:=fun x => b x * d x)
      (ha.integrable_mul hc) (hb.integrable_mul hd)]
    unfold covar a b c d
    ring
  have Him : (ccov μ F G).im = covar μ a d + covar μ b c := by
    rw [ccov,Complex.sub_im, h_im hij, Complex.mul_im, h_re hi,
      h_re hj, h_im hi, h_im hj]
    simp only [Complex.mul_im]
    rw [integral_add (f:=fun x => a x * d x) (g:=fun x => b x * c x)
      (ha.integrable_mul hd) (hb.integrable_mul hc)]
    unfold covar a b c d
    ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Hre,Him]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  exact (add_le_add (add_le_add (hB true true) (hB false false))
    (add_le_add (hB true false) (hB false true))).trans_eq (by ring)
end

namespace Grid
variable {d z bK K c D M N : ℝ} {F G : Sample → ℂ}

def SignedControls (d z bK K c D M N : ℝ) (F G : Sample → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ Q in Square.exhaust, ∀ᶠ j in atTop, ∀ i u : Bool,
    (stage d z bK Q j).Budget (component i (F ∘ view d bK Q j))
      (component u (G ∘ view d bK Q j)) M N K c D δ

theorem pull_ccov (Q : Square) (j : ℕ) (hf : Measurable F) (hg : Measurable G) :
    ccov (dirichlet d z bK Q j) F G =
      ccov (stage d z bK Q j).law (F ∘ view d bK Q j) (G ∘ view d bK Q j) := by
  unfold dirichlet ccov
  rw [integral_map (sample_measurable _ _ _ _).aemeasurable
        (show Measurable (fun x => F x * G x) from hf.mul hg).aestronglyMeasurable,
    integral_map (sample_measurable _ _ _ _).aemeasurable hf.aestronglyMeasurable,
    integral_map (sample_measurable _ _ _ _).aemeasurable hg.aestronglyMeasurable]
  rfl

theorem SignedControls.transfer (hd : 0 < d) (hK : 0 < K) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hf : Measurable F) (hg : Measurable G)
    (hb : SignedControls d z bK K c D M N F G) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ Q in Square.exhaust, ∀ᶠ j in atTop,
      ‖ccov (dirichlet d z bK Q j) F G‖ ≤ 4*K^4*Real.exp (-c*D)*M*N + ε := by
  let δ := ε / (4*K^3*M*N+1)
  have ha : 0 < δ := by unfold δ; positivity
  have ha' : 4*K^3*M*N*δ ≤ ε := by
    have ht : (4*K^3*M*N+1)*δ = ε := mul_div_cancel₀ _ (by positivity : 4*K^3*M*N+1 ≠ 0)
    linarith
  filter_upwards [hb (δ^2) (by positivity)] with Q hQ
  filter_upwards [hQ] with j hj
  have hs : (stage d z bK Q j).Grounded := grounded _ _ _ _ _ hd le_rfl (Or.inl rfl)
  have := (stage d z bK Q j).prob hs
  have hv : Measurable (view d bK Q j) := sample_measurable _ _ _ _
  rw [pull_ccov Q j hf hg]
  exact (ccov_bound (hf.comp hv) (hg.comp hv) (fun i => (hj i true).1)
    (fun u => (hj true u).2.1) (fun i u =>
      (stage d z bK Q j).budget_bound hs hm hn hK ha (hj i u))).trans (by linarith only [ha'])

end Grid
end Debye
