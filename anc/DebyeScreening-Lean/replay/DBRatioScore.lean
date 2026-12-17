import DBRatioGuard
import DBRatioGap

/-! From Gaussian estimates on arbitrary phases and a single weighted
vertex to patch scores.  There is no differentiated-observable assumption. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Grid
open Poisson

variable {j n k : ℕ} {Q q : Square} {s : Fin j} {P : SquareBlock (order Q j) k}
    {d A C M : ℝ} {f : Heights (order Q j) → ℝ}

def ChangeCost (k : ℕ) (d A a C : ℝ) :=
  ∀ (θ θ' : Heights k) (t : ℝ) (v : Site k),
    (∀ i,|θ' i-θ i| *(1+Poisson.dist (node i) (node v)) ≤ 16 * |t|) →
    SqBound (normalLaw k d) (fun u => weightPhase A θ' u - weightPhase A θ u)
      (C*(a*|t|))

def SqCost (P : SquareBlock n k) (d A C : ℝ) (f : Heights n → ℝ) :=
  ∀ (x : Heights n) (θ : Heights k),
    SqBound (normalLaw k d) (fun u => Real.exp (weightPhase A θ u)*f (P.fill d x u)) C

def costLip (d R C : ℝ) := (Real.sqrt (localEnergy d R) + 2*C)*C

lemma weightPhase_cont (θ : Heights k) : Continuous (weightPhase A θ) := by
  unfold weightPhase
  fun_prop

lemma SquareBlock.fill_cont (P : SquareBlock n k) (d : ℝ) (x : Heights n) :
    Continuous (P.fill d x) :=
  continuous_const.add P.inject.continuous_of_finiteDimensional

lemma Grid_normal (hd : 0 < d) (k : ℕ) : IsProbabilityMeasure (normalLaw k d) :=
  (box k d 0 0 .D).prob (grounded k d 0 0 .D hd le_rfl (Or.inl rfl))

theorem SqCost.readout_abs (hd : 0 < d) (h : SqCost P d A C f)
    (x : Heights (order Q j)) : |P.readout d A x f| ≤ C := by
  have := Grid_normal hd k
  exact (h x _).first

theorem SqCost.readout_den (hd : 0 < d) (h : SqCost P d A C (fun _ => 1))
    (x : Heights (order Q j)) : 1 ≤ C * P.readout d A x (fun _ => 1) := by
  have := Grid_normal hd k
  let θ := P.projection (P.lift d x)
  have hp (u : Heights k) : weightPhase A (fun i => θ i + Real.pi) u =
      -(weightPhase A θ u) := by
    simp only [weightPhase,add_right_comm _ Real.pi,Real.cos_add_pi,sum_neg_distrib,mul_neg]
  simp only [SquareBlock.readout,mul_one]
  apply denominator
  · simpa only [mul_one] using h x θ
  simpa only [mul_one,hp] using h x (fun i => θ i + Real.pi)

namespace Panel
variable (h : Panel Q q s P)
include h

theorem readout_change (hd : 0 < d) (hf : Local Q q j f) (hm : Measurable f)
    (hw : ChangeCost k d A (mesh j) C) (hs : SqCost P d A (C*M) f)
    (x : Heights (order Q j)) (p : Site (order Q j)) (hp : p ∉ P.points) (t : ℝ) :
    |P.readout d A (x + t • Pi.single p 1) f - P.readout d A x f| ≤
      costLip d q.radius C * M * (mesh j * |t|) := by
  have := Grid_normal hd k
  let y := x + t • Pi.single p 1
  let D := absorb Q q P d p t
  let θ := P.projection (P.lift d x)
  let φ := P.projection (P.lift d y)
  let ψ := φ + D
  let F (u : Heights k) := Real.exp (weightPhase A φ u)*f (P.fill d y u)
  have hF : Measurable F := (weightPhase_cont φ).rexp.measurable.mul
    (hm.comp (P.fill_cont d y).measurable)
  have hG : (fun u => F (u+D)) =
      fun u => Real.exp (weightPhase A ψ u)*f (P.fill d x u) := by
    funext u
    unfold F
    rw [show f (P.fill d y (u+D)) = f (P.fill d x u) from h.absorb_local hd hf x p t u]
    simp only [weightPhase,ψ,Pi.add_apply,add_assoc,add_comm (D _) (u _)]
  have hh := (box k d 0 0 .D).hellinger (grounded k d 0 0 .D hd le_rfl (Or.inl rfl)) D
    (by unfold mesh; positivity) (h.absorb_energy hd hp t) hF (hs y φ) (by rw [hG]; exact hs x ψ)
  change |(∫ u,F (u+D) ∂normalLaw k d) - P.readout d A y f| ≤ _ at hh
  rw [abs_sub_comm,hG] at hh
  obtain ⟨v,hv⟩ := h.absorb_phase hd hp x t
  have hw' := weight_gap (hs x ψ) (hs x θ) (hw θ ψ t v hv)
  exact (abs_sub_le _ _ _).trans ((add_le_add hh hw').trans_eq (by unfold costLip;ring))

theorem patch_lip (hd : 0 < d) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hf : Local Q q j f) (hm : Measurable f)
    (hw : ChangeCost k d A (mesh j) C) (h1 : SqCost P d A C (fun _ => 1))
    (hs : SqCost P d A (C*M) f) :
    CoordLip (collarRate Q q (((C+C^3)*costLip d q.radius C)*M) s)
      ((box (order Q j) d A 0 .D).patch (inner Q q s) f) := by
  intro p x y hxy
  rw [collarRate]
  split
  next hr =>
    let t := x p - y p
    have he : x = y + t • Pi.single p 1 := by
      funext i
      by_cases hit : i = p
      · simp [hit,t]
      simp [hit,hxy i hit]
    have hp : p ∉ P.points := mt (h.sites _).mpr hr.1
    have hl : 0 ≤ costLip d q.radius C := by unfold costLip;positivity
    have hr1 := h.readout_change hd (show Local Q q j (fun _ => 1) from fun _ _ _ => rfl)
      measurable_const hw (M:=1) (by rwa [mul_one]) y p hp t
    rw [←he,mul_one] at hr1
    have hr2 := h.readout_change hd hf hm hw hs y p hp t
    rw [←he] at hr2
    rw [P.patch_eq A hd h.sites,P.patch_eq A hd h.sites,mul_assoc _ (mesh _)]
    exact ratio_gap hC hl hM (by unfold mesh;positivity) (h1.readout_den hd x)
      (h1.readout_den hd y) (hs.readout_abs hd y) hr2 hr1
  next hr =>
    rw [h.far_patch hd hf p hr x y hxy,sub_self,abs_zero,zero_mul]

end Panel
end Debye.Grid
