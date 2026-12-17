import DBRatioSigned

/-! Product and fixed-mark versions with their different uniformities. -/
open MeasureTheory Filter
noncomputable section
namespace Debye

def ProductControls (d z bK c : ℝ) : Prop :=
  ∀ k : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (q r : Square) (D : ℝ), UnitPair q r D →
    ∀ (i j : ℕ), i+j ≤ k →
      ∀ (s : Fin i → Bool) (t : Fin j → Bool) (w : Fin i → Weight) (u : Fin j → Weight),
        (∀ l, Weight.localTo (w l) q ∧ Weight.unitBound (w l)) →
        (∀ l, Weight.localTo (u l) r ∧ Weight.unitBound (u l)) →
        Grid.SignedControls d z bK K c D 1 1 (vertexProd s w) (vertexProd t u)

def SingleControls (d z bK c : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (s t : Bool) (q r : Square) (D : ℝ), UnitPair q r D →
    ∀ w u : Weight, Weight.localTo w q → Weight.localTo u r →
      Grid.SignedControls d z bK K c D (∫ x, ‖w x‖) (∫ x, ‖u x‖) (Vertex w s) (Vertex u t)

variable {d z bK c : ℝ}
theorem ProductControls.products (hd : 0 < d) (h : ProductControls d z bK c) :
    MeshProducts d z bK c := by
  intro k
  obtain ⟨K,hK,ht⟩ := h k
  refine ⟨4*K^4,by positivity,?_⟩
  intro q r D hp i j hk s t w u hw hu ε he
  simpa only [mul_one] using (ht q r D hp i j hk s t w u hw hu).transfer
    hd hK zero_le_one zero_le_one (measurable_vertexProd s w) (measurable_vertexProd t u) ε he

theorem SingleControls.singles (hd : 0 < d) (h : SingleControls d z bK c) :
    MeshSingles d z bK c := by
  obtain ⟨K,hK,ht⟩ := h
  refine ⟨4*K^4,by positivity,?_⟩
  intro s t q r D hp w u hw hu ε he
  exact (ht s t q r D hp w u hw hu).transfer hd hK
    (integral_nonneg (fun _ => norm_nonneg _)) (integral_nonneg (fun _ => norm_nonneg _))
    (measurable_vertex w s) (measurable_vertex u t) ε he

end Debye
