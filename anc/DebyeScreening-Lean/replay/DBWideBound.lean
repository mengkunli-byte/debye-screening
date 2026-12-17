import DBAnyWindow
open MeasureTheory Filter
noncomputable section
namespace Debye
variable {d z bK c C : ℝ} {ν : Square → Law} {μ : Law}

def WideProducts (μ : Law) (c : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (q r : Square) (D : ℝ), q.radius = ρ → r.radius = ρ → Separated q r D → 10 ≤ D →
      ∀ (i j : ℕ), i+j ≤ k →
        ∀ (s : Fin i → Bool) (t : Fin j → Bool) (w : Fin i → Weight) (u : Fin j → Weight),
          (∀ l, Weight.localTo (w l) q ∧ Weight.unitBound (w l)) →
          (∀ l, Weight.localTo (u l) r ∧ Weight.unitBound (u l)) →
          ‖ccov μ (vertexProd s w) (vertexProd t u)‖ ≤ C * Real.exp (-c*D)

def WideSingles (μ : Law) (c : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧
    ∀ (q r : Square) (D : ℝ), q.radius = ρ → r.radius = ρ → Separated q r D → 10 ≤ D →
      ∀ (s t : Bool) (w u : Weight), Weight.localTo w q → Weight.localTo u r →
        ‖ccov μ (Vertex w s) (Vertex u t)‖ ≤
          C * Real.exp (-c*D) * (∫ x, ‖w x‖) * (∫ x, ‖u x‖)

open Grid in
theorem wideProducts (hd : 0 < d) (hd1 : d < 1) (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hχ : GridChi d z bK C) (hpath : ConnectionDecay d z bK c)
    (hn : MarkMesh d z bK ν) (hv : MarkLimit Square.exhaust ν μ) :
    WideProducts μ c := by
  intro ρ hρ k
  obtain ⟨L,hL,hS⟩ := wide_marks hd hd1 z bK ρ hρ k
  obtain ⟨K,hK,hS'⟩ := bind_slots hχ hpath hd hz hC hL ρ hρ
  refine ⟨4*K^4,by positivity,?_⟩
  intro q r D hq hr hs hD i j hk s t w u hw hu
  have ht : SignedControls d z bK K c D 1 1 (vertexProd s w) (vertexProd t u) := by
    apply sign_join
    intro a b
    exact hS' q r D hq hr hs hD _ _ 1 1 zero_le_one zero_le_one
      ((hS q hq i (by omega) s w hw).slot hd (Reads.marks (fun l => (hw l).1) s) a)
      ((hS r hr j (by omega) t u hu).slot hd (Reads.marks (fun l => (hu l).1) t) b)
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto (hv.cov s t w u).norm
  have hh := ht.transfer hd hK zero_le_one zero_le_one
    (measurable_vertexProd s w) (measurable_vertexProd t u) ε hε
  simp only [mul_one] at hh
  filter_upwards [hh] with Q hQ
  exact le_of_tendsto (MarkLimit.cov (@hn Q) s t w u).norm hQ

open Grid in
theorem wideSingles (hd : 0 < d) (hd1 : d < 1) (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hχ : GridChi d z bK C) (hpath : ConnectionDecay d z bK c)
    (hn : MarkMesh d z bK ν) (hv : MarkLimit Square.exhaust ν μ) :
    WideSingles μ c := by
  intro ρ hρ
  obtain ⟨L,hL,hS⟩ := wide_fixed hd hd1 z bK ρ
  obtain ⟨K,hK,hS'⟩ := bind_slots hχ hpath hd hz hC hL ρ hρ
  refine ⟨4*K^4,by positivity,?_⟩
  intro q r D hq hr hs hD s t w u hw hu
  have ht : SignedControls d z bK K c D (∫ x, ‖w x‖) (∫ x, ‖u x‖)
      (Vertex w s) (Vertex u t) := by
    apply sign_join
    intro a b
    exact hS' q r D hq hr hs hD _ _ _ _ (integral_nonneg fun _ => norm_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _)
      ((hS q hq s w hw).slot hd (Reads.vertex hw s) a)
      ((hS r hr t u hu).slot hd (Reads.vertex hu t) b)
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto (hv.single s t w u).norm
  filter_upwards [ht.transfer hd hK (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _) (measurable_vertex w s)
    (measurable_vertex u t) ε hε] with Q hQ
  exact le_of_tendsto (MarkLimit.single (@hn Q) s t w u).norm hQ
end Debye
