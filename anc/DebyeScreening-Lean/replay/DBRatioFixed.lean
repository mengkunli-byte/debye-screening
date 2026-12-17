import DBRatioCell
open MeasureTheory Filter Finset
noncomputable section
namespace Debye.Grid
open Onsager
variable {Q R : Square} {j k : ℕ} {s : Fin j}
    {P : SquareBlock (order Q j) k} {d q a S z bK t : ℝ} {w : Weight}

namespace Anchor

def common (d q z bK S : ℝ) :=
  max (changeK d q z bK S) (max (densityCost d q bK z S) (budget d q z bK S))

def derivative (d q z bK R : ℝ) :=
  max (costLip d R (common d q z bK (2*(R+3)))) (rate d q z bK (2*(R+3)))

def fixedK (d q z bK R : ℝ) :=
  let C := common d q z bK (2*(R+3))
  (C + C^3)*derivative d q z bK R

lemma common_pos (d q z bK S : ℝ) : 0 < common d q z bK S :=
  zero_lt_one.trans_le ((densityCost_one d q bK z S).trans
    ((le_max_left _ _).trans (le_max_right _ _)))

lemma derivative_nn (d q z bK R : ℝ) : 0 ≤ derivative d q z bK R := by
  have hc := common_pos d q z bK (2*(R+3))
  unfold derivative costLip
  exact le_trans (by positivity) (le_max_left _ _)

lemma fixedK_nn (d q z bK R : ℝ) : 0 ≤ fixedK d q z bK R := by
  have hc := common_pos d q z bK (2*(R+3))
  exact mul_nonneg (by positivity) (derivative_nn _ _ _ _ _)

theorem totals (h : Panel Q R s P) (hk : k = edgeLen R s) (hd : 0 < d)
    (hq : d < q) (he : q < 1) (hu : 1+d ≤ q+q) (z bK : ℝ)
    (hw : w.localTo R) (x : Heights (order Q j)) {p : Site (order Q j)}
    (hp : p ∉ P.points) (t : ℝ) :
    ‖result Q P d z bK w x‖ ≤ common d q z bK (2*(R.radius+3)) * (∫ y, ‖w y‖) ∧
    ‖result Q P d z bK w (x+t • Pi.single p 1) - result Q P d z bK w x‖ ≤
      derivative d q z bK R.radius * (∫ y, ‖w y‖) * (mesh j * |t|) := by
  have hδ : 0 ≤ mesh j*|t| := by unfold mesh; positivity
  have hi := cell_sum (Q:=Q) (P:=P) s.pos w
  unfold result
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hi (common_pos _ _ _ _ _).le)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    by_cases hc : coeffCell Q P w i = 0
    · simp [hc]
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((h.single hk hd hq he hu z bK x hp t i (cell_nonzero s.pos hw i hc)).1.trans
        ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (derivative_nn _ _ _ _ _)) hδ)
  rw [←sum_sub_distrib,mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hc : coeffCell Q P w i = 0
  · simp [hc]
  rw [←mul_sub,norm_mul,mul_comm (derivative _ _ _ _ _),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((h.single hk hd hq he hu z bK x hp t i (cell_nonzero s.pos hw i hc)).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)) (norm_nonneg _)

theorem patch (h : Panel Q R s P) (hk : k = edgeLen R s) (hd : 0 < d)
    (hq : d < q) (he : q < 1) (hu : 1+d ≤ q+q) (z bK : ℝ)
    (hw : w.localTo R) (r b : Bool) :
    CoordLip (collarRate Q R (fixedK d q z bK R.radius * (∫ y, ‖w y‖)) s)
      ((stage d z bK Q j).patch (inner Q R s) (component r (Vertex w b) ∘ view d bK Q j)) := by
  let C := common d q z bK (2*(R.radius+3))
  let A := act d z bK (mesh j)
  have hc := common_pos d q z bK (2*(R.radius+3))
  have hv := h.local_box hd hq he
  have := Grid_normal hd k
  have h₁ : SqCost P d A C (fun _ => 1) := by
    intro x θ
    have hx := hv.sq_cost (P:=P) (z:=z) (bK:=bK) zero_le_one (measurable_const (a:=(1:ℝ)))
      (by intro _; simpa only [one_pow] using
        (SqBound.one (μ:=normalLaw k d))) x θ
    rw [mul_one] at hx
    exact hx.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : ChangeCost k d A (mesh j) C := by
    intro θ φ t v hφ
    exact (change_estimate hd hq hu he hv.sites hv.step hv.inner hv.outer θ φ t v hφ).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hv.step.le (abs_nonneg _)))
  intro p x y hxy
  rw [collarRate]
  split
  next hr =>
    let t := x p - y p
    have hδ : 0 ≤ mesh j*|t| := by unfold mesh;positivity
    have heq : x = y + t • Pi.single p 1 := by
      funext i
      by_cases hit : i = p
      · simp [hit,t]
      simp [hit,hxy i hit]
    have hp : p ∉ P.points := mt (h.sites _).mpr hr.1
    have hr1 := h.readout_change hd (show Local Q R j (fun _ => 1) from fun _ _ _ => rfl)
      measurable_const h₂ (M:=1) (by rwa [mul_one]) y p hp t
    obtain ⟨h₃,h₄⟩ := totals h hk hd hq he hu z bK hw y hp t
    rw [←heq,mul_one] at hr1
    rw [←heq] at h₄
    unfold stage
    rw [P.patch_eq A hd h.sites,P.patch_eq A hd h.sites,mul_assoc _ (mesh _),
      read_cell h hd hw,read_cell h hd hw]
    exact ratio_gap hc.le (derivative_nn d q z bK R.radius)
      (integral_nonneg (fun x => norm_nonneg (w x))) hδ (h₁.readout_den hd x)
      (h₁.readout_den hd y) ((pick_le _ _ _).trans h₃) ((pick_sub _ _ _ _).trans h₄)
      (hr1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ))
  next hr =>
    rw [h.far_patch hd (component_local s.pos (Reads.vertex hw b) r) p hr x y hxy,
      sub_self,abs_zero,zero_mul]

end Anchor

theorem score_fixed (hd : 0 < d) (hd1 : d < 1) (z bK : ℝ) :
    FixedScores d z bK := by
  let q := (1+d)/2
  have hq : d < q := by unfold q;linarith
  have he : q < 1 := by unfold q;linarith
  refine ⟨Anchor.fixedK d q z bK (1/2),Anchor.fixedK_nn _ _ _ _ _,?_⟩
  intro R hr b w hw r
  rw [← hr]
  filter_upwards [Square.large (‖R.center‖ + R.radius + 10)] with Q hQ
  filter_upwards [eventually_ge_atTop 8] with j hj
  intro s
  obtain ⟨P,h⟩ := panels Q R hj s hQ
  exact Anchor.patch h rfl hd hq he (by unfold q;linarith) z bK hw r b

end Debye.Grid
