import DBRatioSlot

/-! The §7.2 end points: a single conditional sensitivity estimate, the
Dirichlet susceptibility, and a connection bound are sufficient.
None of the signed local hypotheses mentions a pair of separated tests. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Debye.Grid

def TestScores (d z bK : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 ≤ L ∧
    ∀ q : Square, q.radius = R → ∀ (F : Sample → ℝ) (M : ℝ), 0 ≤ M →
      Cylinder (boxLocal q) F → (∀ a, |F a| ≤ M) → Native d z bK L M q F

def MarkScores (d z bK : ℝ) : Prop :=
  ∀ k : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ q : Square, q.radius = 1/2 →
    ∀ i : ℕ, i ≤ k → ∀ (s : Fin i → Bool) (w : Fin i → Weight),
      (∀ l, Weight.localTo (w l) q ∧ Weight.unitBound (w l)) →
      SignedNative d z bK L 1 q (vertexProd s w)

def FixedScores (d z bK : ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ q : Square, q.radius = 1/2 →
    ∀ (s : Bool) (w : Weight), Weight.localTo w q →
      SignedNative d z bK L (∫ x, ‖w x‖) q (Vertex w s)

variable {d z bK K c C D M N : ℝ}

theorem sign_join (F G : Sample → ℂ)
    (h : ∀ i u : Bool,
      Controls d z bK K c D M N (component i F) (component u G)) :
    SignedControls d z bK K c D M N F G := by
  intro δ hδ
  have he := eventually_all.mpr fun i => eventually_all.mpr fun u => h i u δ hδ
  filter_upwards [he] with Q hQ
  have hu := eventually_all.mpr fun i => eventually_all.mpr fun u => hQ i u
  filter_upwards [hu] with j hj i u
  cases i <;> cases u
  · exact hj false false
  · exact hj false true
  · exact hj true false
  · exact hj true true

theorem TestScores.mesh (hd : 0 < d) (hz : 0 ≤ z) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hχ : GridChi d z bK C) (hpath : ConnectionDecay d z bK c)
    (h : TestScores d z bK) : MeshMix d z bK c := by
  apply WindowControls.mix hd hc
  intro R hR
  obtain ⟨L,hL,hS⟩ := h R hR
  obtain ⟨K,hK,hS'⟩ := bind_slots hχ hpath hd hz hC hL R hR
  refine ⟨K,hK,?_⟩
  intro q r D hq hr hs hD F G M N hM hN hf hg hF hG
  exact hS' q r D hq hr hs hD F G M N hM hN
    ((hS q hq F M hM hf hF).slot hd hf hF) ((hS r hr G N hN hg hG).slot hd hg hG)

theorem MarkScores.mesh (hd : 0 < d) (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hχ : GridChi d z bK C) (hpath : ConnectionDecay d z bK c)
    (h : MarkScores d z bK) : MeshProducts d z bK c := by
  apply ProductControls.products hd
  intro k
  obtain ⟨L,hL,hS⟩ := h k
  obtain ⟨K,hK,hS'⟩ := bind_slots hχ hpath hd hz hC hL (1/2) (by norm_num)
  refine ⟨K,hK,?_⟩
  rintro q r D ⟨hq,hr,hD,hs⟩ i j hk s t w u hw hu
  apply sign_join
  intro a b
  exact hS' q r D hq hr hs hD _ _ 1 1 zero_le_one zero_le_one
    ((hS q hq i (by omega) s w hw).slot hd (Reads.marks (fun l => (hw l).1) s) a)
    ((hS r hr j (by omega) t u hu).slot hd (Reads.marks (fun l => (hu l).1) t) b)

theorem FixedScores.mesh (hd : 0 < d) (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hχ : GridChi d z bK C) (hpath : ConnectionDecay d z bK c)
    (h : FixedScores d z bK) : MeshSingles d z bK c := by
  apply SingleControls.singles hd
  obtain ⟨L,hL,hS⟩ := h
  obtain ⟨K,hK,hS'⟩ := bind_slots hχ hpath hd hz hC hL (1/2) (by norm_num)
  refine ⟨K,hK,?_⟩
  rintro s t q r D ⟨hq,hr,hD,hs⟩ w u hw hu
  apply sign_join
  intro a b
  exact hS' q r D hq hr hs hD _ _ _ _ (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)
    ((hS q hq s w hw).slot hd (Reads.vertex hw s) a)
    ((hS r hr t u hu).slot hd (Reads.vertex hu t) b)

end Debye.Grid
