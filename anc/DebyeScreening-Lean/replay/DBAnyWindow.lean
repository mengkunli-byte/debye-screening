import DBBulkLaw
/-! The estimate is uniform in the location of a square of *any*
fixed radius. We keep the separation cut at ten physical units. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Debye.Grid
open Onsager
variable {d z bK c C : ℝ}

def WideMarks (d z bK ρ : ℝ) : Prop :=
  ∀ k : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ q : Square, q.radius = ρ →
    ∀ i : ℕ, i ≤ k → ∀ (s : Fin i → Bool) (w : Fin i → Weight),
      (∀ l, Weight.localTo (w l) q ∧ Weight.unitBound (w l)) →
      SignedNative d z bK L 1 q (vertexProd s w)

def WideFixed (d z bK ρ : ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ q : Square, q.radius = ρ →
    ∀ (s : Bool) (w : Weight), Weight.localTo w q →
      SignedNative d z bK L (∫ x, ‖w x‖) q (Vertex w s)

theorem wide_marks (hd : 0 < d) (hd1 : d < 1) (z bK ρ : ℝ) (hρ : 0<ρ) :
    WideMarks d z bK ρ := by
  intro n
  let q := (1+d)/2
  have hq : d < q := by unfold q;linarith
  have he : q < 1 := by unfold q;linarith
  let T (r : ℝ) := markCost d q bK (2*(r+3)) n
  have ht (r : ℝ) : 1 ≤ T r := markCost_one _ _ _ _ _
  refine ⟨overall d q bK z ρ (T ρ),overall_nonneg he
    hρ.le (zero_le_one.trans (ht _)),?_⟩
  intro R hr l hl u w hw i
  rw [←hr]
  filter_upwards [Square.large (‖R.center‖ + R.radius + 10)] with Q hQ
  filter_upwards [eventually_ge_atTop 8] with j hj
  intro s
  obtain ⟨P,h⟩ := panels Q R hj s hQ
  have hm := (component_meas (measurable_vertexProd u w) i).comp
    (sample_measurable (n:=order Q j) Q.center (mesh j) d bK)
  have hw' := Reads.marks (fun l => (hw l).1) u
  apply h.lip hd hq he (by unfold q;linarith) (ht R.radius) zero_le_one
    (component_local s.pos hw' i) hm
  intro x
  rw [mul_one]
  apply (h.local_box hd hq he).mark_cost hl (fun r => shiftedLeg Q P d bK (w r) x)
    (fun r => h.shifted_bound (hw r).2 x) (hm.comp (P.fill_cont d x).measurable)
  intro v
  exact (component_le i (vertexProd u w) _).trans_eq
    (h.product_eq u w (fun r => (hw r).1) x v)

theorem wide_fixed (hd : 0 < d) (hd1 : d < 1) (z bK ρ : ℝ) :
    WideFixed d z bK ρ := by
  let q := (1+d)/2
  have hq : d < q := by unfold q;linarith
  have he : q < 1 := by unfold q;linarith
  refine ⟨Anchor.fixedK d q z bK ρ,Anchor.fixedK_nn _ _ _ _ _,?_⟩
  intro R hr b w hw r
  rw [← hr]
  filter_upwards [Square.large (‖R.center‖ + R.radius + 10)] with Q hQ
  filter_upwards [eventually_ge_atTop 8] with j hj
  intro s
  obtain ⟨P,h⟩ := panels Q R hj s hQ
  exact Anchor.patch h rfl hd hq he (by unfold q;linarith) z bK hw r b

end Debye.Grid
