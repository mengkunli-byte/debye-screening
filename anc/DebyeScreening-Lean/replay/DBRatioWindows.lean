import DBRatioBudget

/-! The exhaustion quantifiers of §7.2. In particular the bound for
nearby or intersecting cylinders needs no shielding hypothesis. -/
open MeasureTheory Filter
noncomputable section
namespace Debye

lemma expectation_abs {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M := by
  have hr := norm_integral_le_of_norm_le_const (μ := μ) (f := f)
    (ae_of_all _ (fun x => (Real.norm_eq_abs _).le.trans (hf x)))
  simpa using hr

lemma covar_crude {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} {M N : ℝ}
    (hf : ∀ x, |f x| ≤ M) (hg : ∀ x, |g x| ≤ N) :
    |covar μ f g| ≤ 2*M*N := by
  have hmn := expectation_abs μ (f:=fun x => f x * g x) (M:=M*N)
    (fun x => by
      rw [abs_mul]
      exact mul_le_mul (hf x) (hg x) (abs_nonneg _) ((abs_nonneg _).trans (hf x)))
  have h₂ := expectation_abs μ hf
  have h₃ := expectation_abs μ hg
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hmn (mul_le_mul h₂ h₃ (abs_nonneg _) ((abs_nonneg _).trans h₂))).trans_eq
    (by ring)

def WindowControls (d z bK c : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ K : ℝ, 0 < K ∧
    ∀ (q r : Square) (D : ℝ), q.radius = R → r.radius = R → Separated q r D →
      10 ≤ D → ∀ (F G : Sample → ℝ) (M N : ℝ), 0 ≤ M → 0 ≤ N →
        Cylinder (boxLocal q) F → Cylinder (boxLocal r) G →
        (∀ a, |F a| ≤ M) → (∀ a, |G a| ≤ N) → Grid.Controls d z bK K c D M N F G

theorem WindowControls.mix {d z bK c : ℝ} (hd : 0 < d) (hc : 0 ≤ c)
    (h : WindowControls d z bK c) : MeshMix d z bK c := by
  intro R hR
  obtain ⟨K,hK,hK'⟩ := h R hR
  let C := K^4 + 2*Real.exp (10*c)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro q r D hq hr hs F G M N hm hn hf hg hF hG ε he
  rcases le_total 10 D with hD|hD
  · have fmeas := hf.measurable (fun i => measurable_eval (i:Test))
    have gmeas := hg.measurable (fun i => measurable_eval (i:Test))
    have ht := (hK' q r D hq hr hs hD F G M N hm hn hf hg hF hG).transfer
      hd hK hm hn fmeas gmeas ε he
    filter_upwards [ht] with Q hQ
    filter_upwards [hQ] with j hj
    have he' : K^4 ≤ C := by unfold C; exact le_add_of_nonneg_right (by positivity)
    exact hj.trans (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he'
      (Real.exp_pos _).le) hm) hn) _)
  filter_upwards with Q
  filter_upwards with j
  have := Grid.dirichlet_prob hd z bK Q j
  have h₂ : 2 ≤ C*Real.exp (-c*D) := by
    have ht : 0 ≤ 10*c+(-c*D) := by linarith only [mul_le_mul_of_nonneg_left hD hc]
    unfold C
    rw [add_mul,mul_assoc 2,← Real.exp_add]
    exact (show 2 ≤ 2*Real.exp (10*c+(-c*D)) by
      linarith only [Real.one_le_exp_iff.mpr ht]).trans (le_add_of_nonneg_left (by positivity))
  exact (covar_crude _ hF hG).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hm) hn).trans
      (le_add_of_nonneg_right he.le))

end Debye
