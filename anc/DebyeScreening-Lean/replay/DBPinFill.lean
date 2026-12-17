import DBPinMassOrder
import DBPinConfig
import DBStripPatch

/-! Assemble both actual pinning budgets. Every admissible strip
is estimated in its own cut box. The quotient comparison instead uses
the single free law with period at the centre of its box. -/
open Finset MeasureTheory Filter
noncomputable section
namespace Debye.Cross
open Grid Pins
variable {d z bK C : ℝ} {N n : ℕ} {η : ℝ} {D : Strip}

theorem period_cost (h : Grid.SLoss d z bK C) (hc : 0≤C)
    (hd : 0<d) (hd1 : d<1) (hz : 0<z) :
    FreeCost d z bK (Trail.freeOrder d bK 1 z C) := by
  filter_upwards [eventually_ge_atTop (10000:ℕ)] with R hR
  filter_upwards [eventually_ge_atTop (16:ℕ)] with N hn
  have hN : 0<N := by omega
  have cfg := config (bK:=bK) hd hd1 hz hN
  obtain ⟨hs,ho⟩ := free_sites hN hR
  have hx : side (R*N) ≤ 49*R*N := by
    have hp : 0<R*N := by positivity
    unfold side
    rw [mul_assoc 49]
    omega
  exact ⟨hd,cfg.act,Trail.free_order (z:=z) cfg (centerPin (R*N)) h hc hn hR hs hx ho⟩

lemma focus_rim {b : Bool} {a : Cell} {c : Site n}
    (hN : 0<N) (hr : 10000≤D.r/940) (hz : D.Inside η a)
    (he : ∀ i, Slits.rangeOf c i = meshRad b N a i) (A t : ℝ) :
    Focus (within (box n d A t .N) (rimSites _ b N D)) (box n d A t .N)
      (Slits.region c (13*(D.r/940)*N)) := by
  refine ⟨?_,filter_subset _ _,rfl,rfl,rfl⟩
  intro e hbond hNear
  obtain ⟨h₁,h₂⟩ := Slits.close_step c ((mem_bonds e).mp hbond)
  simp only [Slits.in_region] at hNear
  have ho : 70*(13*(D.r/940)*N+1) ≤ D.r*N := by
    have hx := Nat.mul_le_mul_right N (show 70*(13*(D.r/940))+70 ≤ D.r by omega)
    rw [add_mul,mul_assoc 70 (13*_)] at hx
    omega
  apply mem_filter.mpr
  refine ⟨hbond,heart_in_rim (by omega) hN ho hz ?_,heart_in_rim (by omega) hN ho hz ?_⟩
  · rw [←he]; omega
  · rw [←he]; omega

theorem strip_cost (h : Grid.SLoss d z bK C) (hc : 0≤C)
    (hd : 0<d) (hd1 : d<1) (hz : 0<z) :
    ∃ U : ℝ, StripCost d z bK U := by
  obtain ⟨K,hK,h⟩ := patch_limit h hc hd hd1 hz
  refine ⟨Trail.hotOrder d bK 1 z K,?_⟩
  intro η hη L
  filter_upwards [h η hη L,config_warm hd hd1 hz bK,
    eventually_ge_atTop ((940*10000)*2^L:ℕ),eventually_gt_atTop 0] with r hw hcfg hr hr'
  filter_upwards [hw,eventually_gt_atTop 0] with N hh hN
  intro b
  have cfg := hcfg N hN
  have hb : Warm (massive d z bK (4*r) N) :=
    ⟨show 0<stiffness d from by unfold stiffness; positivity,
      fun _ => by
        simp only [massive,box,reduceCtorEq,↓reduceIte,add_zero]
        exact mul_pos (heat_pos (by omega)) (pow_pos (by unfold mesh; positivity) _),
      fun _ => cfg.act⟩
  refine ⟨hb,?_⟩
  intro D hD
  have hR : 10000≤D.r/940 := by
    have ht : 940*10000≤D.r :=
      ((Nat.le_div_iff_mul_le (by positivity : 0<2^L)).mpr hr).trans hD.1
    omega
  obtain ⟨a,ha,hz',c,hs,he,hp,ho⟩ := massive_sites b hN hD hR
  refine ⟨a,ha,hz',?_⟩
  have hug : Upper (within (massive d z bK (4*r) N) (rimSites _ b N D)) c N (D.r/940) K :=
    fun S hS => hh b D hD a ha hz' S (fun i hi => hp i (hS hi))
  exact Trail.hot_order cfg hug hK.le (hb.within _).ground hb.pos hR hs
    (focus_rim hN hR hz' he _ _) ho

end Debye.Cross
