import DBMixed
import DBRatioTargets

/-! Two successive limits of *complex* signed covariances.
The one-mark bound has the L¹ norms outside the exponential, so it
can later be disintegrated without a supremum-norm normalization. -/

open MeasureTheory Filter Topology
noncomputable section
namespace Debye

def MarkLimit {α : Type} (l : Filter α) (v : α → Law) (μ : Law) : Prop :=
  ∀ {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight),
    Tendsto (fun i => ∫ a, vertexProd s w a ∂v i) l (𝓝 (∫ a, vertexProd s w a ∂μ))

variable {α : Type} {l : Filter α} {v : α → Law} {μ : Law} {b : Wall}
variable {d z bK c : ℝ} {ν : Square → Law}

lemma MixedLimit.marks (h : MixedLimit l v μ b) : MarkLimit l v μ := by
  intro k s w
  simpa only [Grid.charMixed,Grid.probeMix,Finset.univ_eq_empty,Finset.sum_empty,
    Grid.phase_zero,one_mul] using
      h 0 k Fin.elim0 Fin.elim0 s w (Or.inr (fun i => i.elim0))

lemma VertexMoments.marks (h : VertexMoments ν μ) : MarkLimit Square.exhaust ν μ :=
  fun {_} s w => (h _ s w).2.2

lemma MarkLimit.cov (h : MarkLimit l v μ)
    {i j : ℕ} (s : Fin i → Bool) (t : Fin j → Bool) (w : Fin i → Weight) (u : Fin j → Weight) :
    Tendsto (fun n => ccov (v n) (vertexProd s w) (vertexProd t u)) l
      (𝓝 (ccov μ (vertexProd s w) (vertexProd t u))) := by
  simpa only [vertexProd_append,ccov] using
    (h (Fin.append s t) (Fin.append w u)).sub ((h s w).mul (h t u))

lemma MarkLimit.single (h : MarkLimit l v μ)
    (s t : Bool) (w u : Weight) :
    Tendsto (fun n => ccov (v n) (Vertex w s) (Vertex u t)) l (𝓝 (ccov μ (Vertex w s) (Vertex u t))) := by
  have he (s : Bool) (w : Weight) :
      vertexProd (k:=1) (fun _ => s) (fun _ => w) = Vertex w s := by
    funext a
    simp [Vertex,vertexProd]
  simpa only [he] using h.cov (i:=1) (j:=1) (fun _ => s) (fun _ => t) (fun _ => w) (fun _ => u)

def MarkMesh (d z bK : ℝ) (ν : Square → Law) : Prop :=
  ∀ q, MarkLimit atTop (Grid.dirichlet d z bK q) (ν q)

def SingleBound (μ : Law) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (s t : Bool) (q r : Square) (D : ℝ), UnitPair q r D →
    ∀ w u : Weight, Weight.localTo w q → Weight.localTo u r →
      ‖ccov μ (Vertex w s) (Vertex u t)‖ ≤
        C * Real.exp (-c*D) * (∫ x, ‖w x‖) * (∫ x, ‖u x‖)

theorem MeshProducts.limit (h : MeshProducts d z bK c) (hn : MarkMesh d z bK ν)
    (hv : MarkLimit Square.exhaust ν μ) : VertexDecay μ c := by
  intro k
  obtain ⟨C,hC,h⟩ := h k
  refine ⟨C,hC,?_⟩
  intro q r D hD i j hij s t w u hw hu
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto (hv.cov s t w u).norm
  filter_upwards [h q r D hD i j hij s t w u hw hu ε hε] with Q hQ
  exact le_of_tendsto (MarkLimit.cov (@hn Q) s t w u).norm hQ

theorem MeshSingles.limit (h : MeshSingles d z bK c) (hn : MarkMesh d z bK ν)
    (hv : MarkLimit Square.exhaust ν μ) : SingleBound μ c := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro s t q r D hD w u hw hu
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto (hv.single s t w u).norm
  filter_upwards [h s t q r D hD w u hw hu ε hε] with Q hQ
  exact le_of_tendsto (MarkLimit.single (@hn Q) s t w u).norm hQ

end Debye
