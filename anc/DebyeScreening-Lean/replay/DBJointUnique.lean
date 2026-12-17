import DBCircleLimit

/-! Finite-dimensional tests uniquely identify a law on the cylinder
sigma field. In particular the uncountable set of all compact Borel
weights causes no hidden common-null-set requirement. -/

open MeasureTheory Filter Topology
open scoped Classical
noncomputable section

namespace Debye.Extension

theorem decode_map (μ : Law) : (μ.map encode).map decode = μ := by
  rw [Measure.map_map decode_meas encode_meas,
    show decode ∘ encode = id from funext decode_encode, Measure.map_id]

def fillerTest : Test := ⟨fun _ => 0,contDiff_const,by simp [HasCompactSupport]⟩
def fillerWeight : Weight := (Square.centered 1).window

def pickReal : Coord → Test := Sum.elim id (fun _ => fillerTest)
def pickMark : Coord → Weight := Sum.elim (fun _ => fillerWeight) (Sum.elim id id)

def pick {n : ℕ} (p : Fin n → Coord) (y : View.Raw n n) (i : Fin n) : ℝ :=
  match p i with
  | .inl _ => y.1 i
  | .inr (.inl _) => (y.2 i).re
  | .inr (.inr _) => (y.2 i).im

lemma pick_cont {n : ℕ} (p : Fin n → Coord) : Continuous (pick p) := by
  apply continuous_pi
  intro i
  unfold pick
  split <;> fun_prop

lemma pick_exact {n : ℕ} (p : Fin n → Coord) (x : Sample) :
    pick p (finiteView (pickReal ∘ p) (pickMark ∘ p) x) = encode x ∘ p := by
  funext i
  simp only [pick,finiteView,Function.comp_apply]
  rcases p i with f|w|w <;> rfl

lemma project_joint {α : Type} {l : Filter α} {v : α → Law} {μ : Law}
    (h : JointAlong l v μ .D) {κ : Type} [Fintype κ] (p : κ → Coord)
    (G : BoundedContinuousFunction (κ → ℝ) ℝ) :
    Tendsto (fun i => ∫ x, G (encode x ∘ p) ∂v i) l (𝓝 (∫ x, G (encode x ∘ p) ∂μ)) := by
  let e := Fintype.equivFin κ
  let s := p ∘ e.symm
  let F := fun z => G (pick s z ∘ e)
  have hc : Continuous F := G.continuous.comp
    (continuous_pi fun i => (continuous_apply _).comp (pick_cont s))
  have he (x : Sample) : F (finiteView (pickReal ∘ s) (pickMark ∘ s) x) = G (encode x ∘ p) := by
    unfold F
    rw [pick_exact]
    simp [s,Function.comp_assoc]
  simpa only [he] using h _ _ (pickReal ∘ s) (pickMark ∘ s) (Or.inl rfl) F hc
    ⟨‖G‖,fun z => G.norm_coe_le_norm _⟩

end Debye.Extension
namespace Debye
open Extension

theorem JointAlong.unique {α : Type} {l : Filter α} [l.NeBot]
    {v : α → Law} {μ τ : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure τ]
    (h : JointAlong l v μ .D) (h' : JointAlong l v τ .D) : μ = τ := by
  have h₁ : IsProbabilityMeasure (μ.map encode) :=
    (Measure.isProbabilityMeasure_map_iff encode_meas.aemeasurable).mpr inferInstance
  have h₂ : IsProbabilityMeasure (τ.map encode) :=
    (Measure.isProbabilityMeasure_map_iff encode_meas.aemeasurable).mpr inferInstance
  have he : μ.map encode = τ.map encode := by
    refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders fun _ : Coord => ℝ)
      (fun _ => Set.univ) generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders (Set.iUnion_const _) (fun _ => univ_mem_measurableCylinders _)
      (fun _ => measure_ne_top _ _) ?_
    intro A hA
    obtain ⟨I,t,ht,rfl⟩ := (mem_measurableCylinders _).mp hA
    have hm := Finset.measurable_restrict (X:=fun _ : Coord => ℝ) I
    rw [cylinder,← Measure.map_apply hm ht,← Measure.map_apply hm ht,
      Measure.map_map hm encode_meas,Measure.map_map hm encode_meas]
    suffices e : μ.map (I.restrict ∘ encode) = τ.map (I.restrict ∘ encode) from
      congrArg (fun m => m t) e
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro G
    rw [integral_map (hm.comp encode_meas).aemeasurable G.continuous.aestronglyMeasurable,
      integral_map (hm.comp encode_meas).aemeasurable G.continuous.aestronglyMeasurable]
    exact tendsto_nhds_unique (project_joint h (fun i : I => i.val) G)
      (project_joint h' (fun i : I => i.val) G)
  exact (decode_map μ).symm.trans ((congrArg (fun m : Measure ArraySpace => m.map decode) he).trans
    (decode_map τ))

end Debye
