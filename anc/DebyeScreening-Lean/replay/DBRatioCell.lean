import DBRatioRoot
import DBGridL2

open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Anchor
open Onsager
variable {Q R : Square} {j k : ℕ} {s : Fin j}
    {P : SquareBlock (order Q j) k} {d q a S z bK t : ℝ} {w : Weight}

lemma w_int (w : Weight) : Integrable w.toFun := by
  obtain ⟨C,hC⟩ := w.bdd
  let K := tsupport w.toFun
  have hk : IsCompact K := w.compact
  have hi : IntegrableOn w.toFun K :=
    IntegrableOn.of_bound hk.measure_lt_top w.meas.aestronglyMeasurable C
      (ae_of_all _ hC)
  have he : K.indicator w.toFun = w.toFun := by
    apply Set.indicator_eq_self.mpr
    exact subset_tsupport _
  rw [← he]
  exact hi.integrable_indicator hk.measurableSet

def coeffCell (Q : Square) {j k : ℕ} (P : SquareBlock (order Q j) k)
    (w : Weight) (i : Site k) := ∫ x in cell Q.center (mesh j) (P.put i), w x

lemma cell_sum (hj : 0 < j) (w : Weight) :
    ∑ i,‖coeffCell Q P w i‖ ≤ ∫ x, ‖w x‖ := by
  have ha : 0 < mesh j := by unfold mesh; positivity
  have hd : Pairwise (Function.onFun Disjoint (fun i => cell Q.center (mesh j) (P.put i))) :=
    fun _ _ h => cells_pairwise _ ha (fun he => h (P.put.injective he))
  have hi := (w_int w).norm
  have ht : (∫ x in ⋃ i, cell Q.center (mesh j) (P.put i),‖w x‖) ≤ ∫ x,‖w x‖ :=
    setIntegral_le_integral hi (ae_of_all _ fun _ => norm_nonneg _)
  rw [integral_iUnion_fintype (fun i => measurable_cell _ _ (P.put i)) hd
    (fun _ => hi.integrableOn)] at ht
  exact (sum_le_sum fun i _ => norm_integral_le_integral_norm _).trans ht

lemma cell_nonzero (hj : 0 < j) (hw : w.localTo R) (i : Site k)
    (hi : coeffCell Q P w i ≠ 0) : distCell Q R j (P.put i) ≤ R.radius+1 := by
  have ha : 0 < mesh j := by unfold mesh; positivity
  have hp : 0 < amplitude 1 0 (mesh j) := by unfold amplitude; positivity
  by_contra hu
  have he := leg_zero (Q:=Q) (d:=1) (bK:=0) hj hw (P.put i) hu
  change amplitude 1 0 (mesh j) • coeffCell Q P w i = 0 at he
  exact (smul_ne_zero hp.ne' hi) he

def pick (r b : Bool) (z : ℂ) : ℝ :=
  if r then (signed z b).re else (signed z b).im

lemma pick_le (r b : Bool) (z : ℂ) : |pick r b z| ≤ ‖z‖ := by
  have h : ‖signed z b‖ = ‖z‖ := by cases b <;> simp [signed]
  rw [← h]
  cases r
  · exact Complex.abs_im_le_norm _
  exact Complex.abs_re_le_norm _

lemma pick_sub (r b : Bool) (z w : ℂ) : |pick r b z - pick r b w| ≤ ‖z-w‖ := by
  have h : pick r b (z-w) = pick r b z - pick r b w := by
    cases r <;> cases b <;> simp [pick,signed]
  rw [← h]
  exact pick_le _ _ _

lemma pick_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℂ} (hf : Integrable F μ) (r b : Bool) :
    (∫ x,pick r b (F x) ∂μ) = pick r b (∫ x,F x ∂μ) := by
  have hr : (∫ x,(F x).re ∂μ) = (∫ x,F x ∂μ).re := integral_re hf
  have hi : (∫ x,(F x).im ∂μ) = (∫ x,F x ∂μ).im := integral_im hf
  cases r <;> cases b <;> simp [pick,signed,hr,hi,integral_neg]

lemma pick_smul (r b : Bool) (a : ℝ) (z : ℂ) :
    pick r b (a • z) = a * pick r b z := by
  cases r <;> cases b <;> simp [pick,signed,Complex.real_smul]

def result (Q : Square) {j k : ℕ} (P : SquareBlock (order Q j) k)
    (d z bK : ℝ) (w : Weight) (x : Heights (order Q j)) :=
  ∑ i, coeffCell Q P w i * mark d z bK (mesh j) i (P.projection (P.lift d x))

theorem read_cell (h : Panel Q R s P) (hd : 0 < d) (hw : w.localTo R)
    (z bK : ℝ) (r b : Bool) (x : Heights (order Q j)) :
    P.readout d (act d z bK (mesh j)) x
      (component r (Vertex w b) ∘ view d bK Q j) =
      pick r b (result Q P d z bK w x) := by
  have := Grid_normal hd k
  let θ := P.projection (P.lift d x)
  let A := act d z bK (mesh j)
  let V := amplitude d bK (mesh j)
  let F (i : Site k) (u : Heights k) :=
    coeffCell Q P w i * (Real.exp (weightPhase A θ u) • front V i θ u)
  have hi (i : Site k) (_ : i ∈ univ) : Integrable (F i) (normalLaw k d) :=
    (front_int A V i θ).const_mul _
  have hr : result Q P d z bK w x = ∫ u, ∑ i,F i u ∂normalLaw k d := by
    rw [integral_finsetSum _ hi]
    simp only [F,integral_const_mul]
    rfl
  rw [hr,← pick_integral (integrable_finsetSum _ hi),SquareBlock.readout]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have he (x : Sample) : component r (Vertex w b) x = pick r b (x.2 w) := by
    cases r <;> rfl
  simp only [Function.comp_apply,he]
  rw [h.wave_eq hw,←pick_smul]
  apply congrArg (pick r b)
  rw [wave,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [F,front,phase_add,shiftedLeg,innerLeg,leg,signed,↓reduceIte,θ,V,
    coeffCell,Complex.real_smul]
  ring

end Debye.Grid.Anchor
