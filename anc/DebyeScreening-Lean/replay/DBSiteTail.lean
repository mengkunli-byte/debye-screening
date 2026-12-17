import DBMarkedTail
import DBWatch
import DBPlateauLimit
import DBGridChi

/-!
# Finite real-box path bound from unmarked local tests

The analytic inputs are susceptibility and comparison of separated
periodic tests on the field. The connection event, its marks, winding
numbers and finite-size errors have all been eliminated from the inputs.
-/

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical
namespace Debye.Cross
open RealBox

variable {d n L R : ℕ} (B : RealBox (Grid.Site d)) {o x : Cell}
    {T C D p : ℝ} {J : Cell → Finset (Grid.Site d)} {a b : Grid.Site d → ℝ}

def Control (o : Cell) (R n : ℕ) (J : Cell → Finset (Grid.Site d)) (L : ℕ) (T p : ℝ) :=
  ∀ F ⊆ square n, Apart F →
    (∫ v, ∏ x ∈ F, watch B o R n J L T x v ∂B.law) ≤ (p^2500)^F.card

theorem physical_bound (h : B.Grounded) (hb : B.bonds ⊆ Grid.bonds d)
    (hχ : FieldChi B C) (ht : Tile n L J)
    (hC : C/L ≤ 1/4) (hT : 1 ≤ 2*T) (hn : 0 < n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : Rate p) (ha : Control B o R n J L T p)
    (hg : Protected o R n x D a b) :
    B.probConnect a b ≤ Real.exp (-D)+Real.exp (-(n:ℝ)/8)+16*(C/L)/mass n := by
  have := B.marked_prob h
  refine marked_plateau B h hb hχ ht hC hT hn (E:=alarm o R n J L T)
    (K:=label J L T) ?_ hr alarm_sub (alarm_cal (by linarith)) alarm_trip hg
  exact sparse_of_colors hp hp' alarm_sub (fun _ hx => alarm_meas hx)
    (fun F hf hF => (watch_upper B h hg.size hf hF).trans (ha F hf hF))

lemma of_grid_chi {β z bK : ℝ} (hc : Grid.GridChi β z bK C) :
    ∀ᶠ q in Square.exhaust, ∀ᶠ N in (atTop : Filter ℕ),
      FieldChi (Grid.box (Grid.order q N) β (Grid.act β z bK (Grid.mesh N)) 0 .D) (C*N^2) := by
  filter_upwards [hc] with q hq
  filter_upwards [hq] with N hn
  intro I
  simpa only [mul_ite,mul_one,mul_zero,ite_pow,one_pow,zero_pow,OfNat.ofNat_ne_zero,
    ne_eq,not_false_eq_true,sum_boole,univ_inter,←sum_filter,filter_mem_eq_inter]
    using hn (fun i => if i ∈ I then 1 else 0)

end Debye.Cross
