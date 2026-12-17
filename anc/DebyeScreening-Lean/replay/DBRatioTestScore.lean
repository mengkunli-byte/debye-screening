import DBRatioPhaseSq
open MeasureTheory Filter Finset
noncomputable section
namespace Debye

lemma sq_const {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 ≤ a) :
    SqBound μ (fun _ => a) a := by
  exact ⟨ha,memLp_const _,by simp⟩

namespace Grid
open Onsager
variable {n k j : ℕ} {d q bK z S T a M C : ℝ} {Q R : Square} {s : Fin j}
    {P : SquareBlock (order Q j) k}

def baseC (d q bK z S T : ℝ) := changeK d q z bK S + densityCost d q bK z S * T

lemma baseC_nonneg (he : q < 1) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    0 ≤ baseC d q bK z S T :=
  add_nonneg (change_nonneg he hS) (mul_nonneg (zero_le_one.trans (densityCost_one _ _ _ _ _)) hT)

def overall (d q bK z R T : ℝ) :=
  let C := baseC d q bK z (2*(R+3)) T
  (C+C^3)*costLip d R C

lemma overall_nonneg (he : q < 1) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    0 ≤ overall d q bK z S T := by
  have hc := baseC_nonneg (d:=d) (z:=z) (bK:=bK) he (by positivity : 0 ≤ 2*(S+3)) hT
  unfold overall costLip
  dsimp only
  positivity

lemma LocalBox.sq_cost (h : LocalBox k a S d q) (hM : 0 ≤ M)
    {f : Heights n → ℝ} {P : SquareBlock n k} (hf : Measurable f)
    (hm : ∀ x,SqBound (normalLaw k d) (fun u => (f (P.fill d x u))^2) (M^2)) :
    SqCost P d (act d z bK a) (densityCost d q bK z S * M) f := by
  intro x θ
  exact SqBound.product (h.phase_sq θ) (hm x)
    (zero_le_one.trans (densityCost_one _ _ _ _ _)) hM
    (((weightPhase_cont θ).rexp.measurable.mul (hf.comp
      (P.fill_cont d x).measurable)).aestronglyMeasurable)

lemma Panel.local_box (h : Panel Q R s P) (hd : 0 < d) (hq : d < q)
    (he : q < 1) : LocalBox k (mesh j) (2*(R.radius+3)) d q := by
  have hj := s.pos
  have hk := h.lower
  refine ⟨hd,hq,he,hj.trans_le hk,by unfold mesh;positivity,?_,h.upper⟩
  rw [mesh,←div_eq_mul_inv,one_le_div (by positivity)]
  exact_mod_cast hk

theorem Panel.lip (h : Panel Q R s P) (hd : 0 < d) (hq : d < q)
    (he : q < 1) (hu : 1+d ≤ q+q) (hT : 1 ≤ T) (hM : 0 ≤ M)
    {f : Heights (order Q j) → ℝ} (hf : Local Q R j f) (hm : Measurable f)
    (ht : ∀ x,SqBound (normalLaw k d) (fun u => (f (P.fill d x u))^2) ((T*M)^2)) :
    CoordLip (collarRate Q R (overall d q bK z R.radius T*M) s)
      ((stage d z bK Q j).patch (inner Q R s) f) := by
  have hb := h.local_box hd hq he
  have hs := (zero_le_one.trans hb.inner).trans hb.outer
  have hm' := zero_le_one.trans hT
  have hd' := zero_le_one.trans (densityCost_one d q bK z (2*(R.radius+3)))
  have hk := change_nonneg (d:=d) (z:=z) (bK:=bK) he hs
  apply h.patch_lip hd (baseC_nonneg he hs hm') hM hf hm
  · intro θ φ t v hx
    exact (change_estimate hd hq hu he hb.sites hb.step hb.inner hb.outer θ φ t v hx).mono
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg hd' hm')) (mul_nonneg hb.step.le (abs_nonneg _)))
  · have := Grid_normal hd k
    intro x θ
    have hx := hb.sq_cost (P:=P) (z:=z) (bK:=bK) zero_le_one (measurable_const (a:=(1:ℝ)))
      (by intro _; simpa only [one_pow] using
        (SqBound.one (μ:=normalLaw k d))) x θ
    exact hx.mono ((mul_le_mul_of_nonneg_left hT hd').trans (le_add_of_nonneg_left hk))
  · intro x θ
    exact (hb.sq_cost (mul_nonneg hm' hM) hm ht x θ).mono
      (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk) hM)

theorem score_test (hd : 0 < d) (hd1 : d < 1) (z bK : ℝ) : TestScores d z bK := by
  intro B hB
  let q := (1+d)/2
  have hq : d < q := by unfold q;linarith
  have he : q < 1 := by unfold q;linarith
  refine ⟨overall d q bK z B 1,overall_nonneg he hB.le zero_le_one,?_⟩
  rintro R rfl F M hM hF hL
  filter_upwards [Square.large (‖R.center‖ + R.radius + 10)] with Q hQ
  filter_upwards [eventually_ge_atTop 8] with j hj
  intro s
  obtain ⟨P,h⟩ := panels Q R hj s hQ
  have hm := (hF.measurable fun i => measurable_eval (i:Test)).comp
    (sample_measurable (n:=order Q j) Q.center (mesh j) d bK)
  apply h.lip hd hq he (by unfold q; linarith) le_rfl hM (local_test hF) hm
  intro x
  have := Grid_normal hd (edgeLen R s)
  rw [one_mul]
  apply (sq_const (sq_nonneg M)).less ((hm.comp (P.fill_cont d x).measurable).pow_const _)
  intro y
  rw [abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs,Function.comp_apply,view] using pow_le_pow_left₀ (abs_nonneg _) (hL (view d bK Q j (P.fill d x y))) 2

end Grid
end Debye
