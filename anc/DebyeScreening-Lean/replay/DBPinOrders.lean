import DBPinTrails
import DBRatioStarts

/-! The periodic first insertion is paid exactly once. Every further
term is paid by the likelihood-ratio estimate in a genuinely pinned
real box. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Trail
open Pins Cross Slits
variable {n N R : ℕ} {c : Site n} {d z bK C M Z : ℝ}

def freeCeil (d bK M Z C : ℝ) :=
  max (Pool.postage d C) (firstPrice (Slits.budget d bK M Z 6) (liftExpense d))

def freeOrder (d bK M Z C : ℝ) :=
  billed (Slits.price d bK M Z (Pool.localPrice d C + 81) 6) (freeCeil d bK M Z C)

theorem free_order (cfg : Config N d bK M Z 0 (rowAct d z bK N))
    (p : Site n) (h : SLoss d z bK C) (hc : 0≤C) (hn : 16≤N)
    (hR : 10000≤R) (hs : SitesSafe c N R) (hu : n≤49*R*N)
    {Ok : Finset (Site n) → Finset (Site n) → Prop}
    (ho : ∀ j k,Ok (traceAt c N R 8 j) (traceAt c N R 11 k)) :
    Nonempty (Invoice (periodBox p cfg.pos cfg.act) Ok (freeOrder d bK M Z C)) := by
  obtain ⟨⟨X⟩,⟨Y⟩⟩ := build hs cfg.unit hR
  let P := periodBox p cfg.pos cfg.act
  let F := freeCeil d bK M Z C
  have hF : 0≤F := (Pool.postage_pos cfg.pos hc).le.trans (le_max_left _ _)
  have hD := price_nn cfg.small cfg.strength bK M (Pool.localPrice d C + 81) 6
  have hm := room_of_safe hs
  have hf : Focus P.B (box n d (rowAct d z bK N) 0 .N) (region c (13*R*N)) :=
    ⟨fun _ h _ => h,Subset.refl _,rfl,rfl,rfl⟩
  refine send X Y hs ho hD hF (pack X Y hD (record P p N) ?_ ?_ ?_)
  · intro i hi j hj
    refine Av.trans (X.averaged_record Y P p cfg.pos cfg.act hc h hn hu rfl hi hj)
      (Av.point fun _ => total_inc (le_max_left _ _))
  · intro w v
    exact (X.start_free Y w v cfg hm p).trans (le_max_right _ _)
  intro i hi j hj ht w v
  let H := X.old Y i j (w,v)
  have hh := X.old_ne Y ht (w,v)
  have hg := ground_grounded P.B H (P.interior _ hh)
  have hχ : Trace P.B H c N R (Pool.localPrice d C) := fun S _ hS =>
    X.old_regional Y P cfg.pos cfg.act hc h hn rfl hi hj ht (w,v) S hS
  rw [record_eq P p N _ hh]
  exact X.insert Y w v P cfg hm hf hi hj ht rfl hχ hg (fun _ _ _ _ => le_rfl)

end Debye.Grid.Trail
