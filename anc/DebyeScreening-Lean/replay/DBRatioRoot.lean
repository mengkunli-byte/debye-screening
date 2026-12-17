import DBRatioNest
import DBRatioMarginal
import DBRatioCost

/-! A single insertion: Gaussian disintegration at a smaller, concentric
square. Its inner coefficient is controlled before applying Cauchy to
the outer density. No uniform second moment of a point mark is needed. -/
open Finset MeasureTheory
noncomputable section
namespace Debye.Grid
open Anchor Poisson

variable {Q R : Square} {j k m : ℕ} {s : Fin j}
    {P : SquareBlock (order Q j) k} {d q a S z bK t : ℝ}
    {θ φ : Heights k} {T : SquareBlock k m} {r : Site m}

namespace Anchor

def mark (d z bK a : ℝ) (i : Site k) (θ : Heights k) :=
  mean (normalLaw k d) (act d z bK a) (amplitude d bK a) i θ

def budget (d q z bK S : ℝ) :=
  densityCost d q bK z S * cap d q z bK

def rate (d q z bK S : ℝ) :=
  (4 * changeK d q z bK S + 32) * budget d q z bK S

lemma budget_nn (d z bK S : ℝ) (he : q < 1) : 0 ≤ budget d q z bK S :=
  mul_nonneg (zero_le_one.trans (densityCost_one _ _ _ _ _)) (cap_nn d z bK he)

lemma rate_nn (d z bK : ℝ) (he : q < 1) (hs : 0 ≤ S) : 0 ≤ rate d q z bK S :=
  mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (change_nonneg he hs)) (by norm_num))
    (budget_nn _ _ _ _ he)

theorem outer_bound (h : LocalBox k a S d q) (hr : Peak r a d q)
    (θ : Heights k) (z bK : ℝ) :
    ‖mark d z bK a (T.put r) θ‖ ≤ budget d q z bK S := by
  have := Grid_normal h.pos k
  obtain ⟨h₁,h₂⟩ := reroot T h.pos (act d z bK a) (amplitude d bK a) r θ
  rw [mark,h₂]
  exact value (u:=T.outer (act d z bK a) θ)
    (f:=fun x => mark d z bK a r (T.projection (θ+T.lift d x)))
    (T.outer_exp h θ) (fun _ => hr.bound _ _ _) (cap_nn _ _ _ h.upper) h₁

theorem outer_change (h : LocalBox k a S d q) (hr : Peak r a d q)
    (hu : 1+d ≤ q+q) (z bK : ℝ) (v : Site k)
    (hδ : ∀ i,|φ i-θ i| *(1+Poisson.dist (node i) (node v)) ≤ 16 * |t|)
    (hin : ∀ i ∈ T.points, |φ i-θ i| ≤ 32*a*|t|) :
    ‖mark d z bK a (T.put r) φ - mark d z bK a (T.put r) θ‖ ≤
      rate d q z bK S * (a*|t|) := by
  have := Grid_normal h.pos k
  obtain ⟨h₁,h₂⟩ := reroot T h.pos (act d z bK a) (amplitude d bK a) r φ
  obtain ⟨h₃,h₄⟩ := reroot T h.pos (act d z bK a) (amplitude d bK a) r θ
  have hc := cap_nn d z bK h.upper
  have ha := h.step
  rw [mark,mark,h₂,h₄]
  apply (difference (u:=T.outer (act d z bK a) φ) (v:=T.outer (act d z bK a) θ)
    (f:=fun x => mark d z bK a r (T.projection (φ+T.lift d x)))
    (g:=fun x => mark d z bK a r (T.projection (θ+T.lift d x)))
    (T.outer_exp h φ) (T.outer_exp h θ) (T.outer_delta h hu v hδ)
    (fun _ => hr.bound z bK _) (fun x => hr.change z bK (δ:=32*a*|t|) (fun i => by
      simp only [SquareBlock.projection,Pi.add_apply,add_sub_add_right_eq_sub]
      exact hin _ (T.image i))) hc (by positivity) h₁ h₃).trans_eq
  unfold rate budget
  ring
end Anchor

namespace Panel
variable (h : Panel Q R s P)
include h

lemma difference_load (hd : 0 < d) (x : Heights (order Q j))
    {p : Site (order Q j)} (hp : p ∉ P.points) (t : ℝ) :
    ∃ v : Site k, ∀ i : Site k,
      |P.projection (P.lift d (x+t • Pi.single p 1)) i -
        P.projection (P.lift d x) i| *
      (1+Poisson.dist (node i) (node v)) ≤ 16 * |t| := by
  obtain ⟨v,hv⟩ := h.nearest p
  refine ⟨v,fun i => ?_⟩
  have hx := P.response_estimate hd hp (P.put i) (P.image i)
  rw [P.lift_add hd]
  simp only [SquareBlock.projection,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    add_sub_cancel_left,abs_mul]
  apply (mul_le_mul_of_nonneg_left (hv i) (by positivity)).trans
  unfold SquareBlock.response at hx
  linarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg t)]

theorem single (hk : k = edgeLen R s) (hd : 0 < d)
    (hq : d < q) (he : q < 1) (hu : 1+d ≤ q+q) (z bK : ℝ)
    (x : Heights (order Q j)) {p : Site (order Q j)} (hp : p ∉ P.points) (t : ℝ)
    (i : Site k) (hi : distCell Q R j (P.put i) ≤ R.radius+1) :
    ‖Anchor.mark d z bK (mesh j) i (P.projection (P.lift d x))‖ ≤
        Anchor.budget d q z bK (2*(R.radius+3)) ∧
    ‖Anchor.mark d z bK (mesh j) i (P.projection (P.lift d (x+t • Pi.single p 1))) -
      Anchor.mark d z bK (mesh j) i (P.projection (P.lift d x))‖ ≤
        Anchor.rate d q z bK (2*(R.radius+3)) * (mesh j * |t|) := by
  obtain ⟨m,T,r,hr,h₁,h₂⟩ := h.nest hk hd hq he hi
  obtain ⟨v,hv⟩ := h.difference_load hd x hp t
  rw [←hr]
  refine ⟨outer_bound (h.local_box hd hq he) h₁ _ _ _,outer_change
    (h.local_box hd hq he) h₁ hu z bK v hv ?_⟩
  intro i hi
  simp only [SquareBlock.projection,P.lift_add hd,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,add_sub_cancel_left,abs_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h.near hd hp (h₂ i hi)) (abs_nonneg _)

end Panel
end Debye.Grid
