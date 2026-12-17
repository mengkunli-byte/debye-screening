import DBRatioMoment
import DBRatioTargets
import DBGapTransfer

/-! Reduction of the mesh budget to single-patch estimates, fourth moments
and the open path event. Groundedness, conditional averaging, association
and the sign-cancellation estimate are all proved, not hypotheses. -/
open MeasureTheory Filter
noncomputable section
namespace Debye
namespace RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι)
    {f g : (ι → ℝ) → ℝ} {M N K D c δ : ℝ}

def Budget (f g : (ι → ℝ) → ℝ) (M N K c D δ : ℝ) : Prop :=
  MemLp f 2 B.law ∧ MemLp g 2 B.law ∧
  ∃ a b : ι → ℝ, Nonempty (B.Shields f g a b (K*M) (K*N)) ∧
    B.fourth a ≤ K^2 ∧ B.fourth b ≤ K^2 ∧
    B.probConnect a b ≤ K^2 * Real.exp (-2*c*D) + δ

theorem budget_bound (h : B.Grounded) (hM : 0 ≤ M) (hN : 0 ≤ N) (hK : 0 < K)
    (hd : 0 < δ) (hb : B.Budget f g M N K c D (δ^2)) :
    |covar B.law f g| ≤ K^4*Real.exp (-c*D)*M*N + K^3*M*N*δ := by
  obtain ⟨If,Ig,a,b,⟨L⟩,hF,hG,hc⟩ := hb
  have he : Real.exp (-2*c*D) = (Real.exp (-c*D))^2 := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  rw [he] at hc
  have hw : B.probConnect a b ≤ (K*Real.exp (-c*D)+δ)^2 := by
    linarith only [hc, mul_nonneg (mul_nonneg hK.le (Real.exp_pos (-c*D)).le) hd.le]
  exact (B.shield_bound h If Ig L).trans
    ((mul_le_mul_of_nonneg_left (B.cluster_bound a b h hK (by positivity) hF hG hw)
      (by positivity : 0 ≤ K*M*(K*N))).trans_eq (by ring))
end RealBox

namespace Grid

abbrev stage (d z bK : ℝ) (Q : Square) (j : ℕ) :=
  box (order Q j) d (act d z bK (mesh j)) 0 .D

abbrev view (d bK : ℝ) (Q : Square) (j : ℕ) :=
  sample (n:=order Q j) Q.center (mesh j) d bK

def Controls (d z bK K c D M N : ℝ) (F G : Sample → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ Q in Square.exhaust, ∀ᶠ j in atTop,
    (stage d z bK Q j).Budget (F ∘ view d bK Q j) (G ∘ view d bK Q j) M N K c D δ

variable {d z bK K c D M N : ℝ} {F G : Sample → ℝ}

theorem pull_cov (Q : Square) (j : ℕ) (hf : Measurable F) (hg : Measurable G) :
    covar (dirichlet d z bK Q j) F G =
      covar (stage d z bK Q j).law (F ∘ view d bK Q j) (G ∘ view d bK Q j) := by
  unfold dirichlet covar
  rw [integral_map (sample_measurable _ _ _ _).aemeasurable (show Measurable (fun x => F x * G x) from hf.mul hg).aestronglyMeasurable,
    integral_map (sample_measurable _ _ _ _).aemeasurable hf.aestronglyMeasurable,
    integral_map (sample_measurable _ _ _ _).aemeasurable hg.aestronglyMeasurable]
  rfl

theorem Controls.transfer (hd : 0 < d) (hK : 0 < K) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hf : Measurable F) (hg : Measurable G)
    (hb : Controls d z bK K c D M N F G) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ Q in Square.exhaust, ∀ᶠ j in atTop,
      |covar (dirichlet d z bK Q j) F G| ≤ K^4*Real.exp (-c*D)*M*N + ε := by
  let δ := ε / (K^3*M*N+1)
  have ha : 0 < δ := by unfold δ; positivity
  have ha' : K^3*M*N*δ ≤ ε := by
    have ht : (K^3*M*N+1)*δ = ε := mul_div_cancel₀ _ (by positivity : K^3*M*N+1 ≠ 0)
    linarith
  filter_upwards [hb (δ^2) (by positivity)] with Q hQ
  filter_upwards [hQ] with j hj
  rw [pull_cov Q j hf hg]
  exact ((stage d z bK Q j).budget_bound
    (grounded _ _ _ _ _ hd le_rfl (Or.inl rfl)) hm hn hK ha hj).trans
    (add_le_add_right ha' _)

end Grid
end Debye
