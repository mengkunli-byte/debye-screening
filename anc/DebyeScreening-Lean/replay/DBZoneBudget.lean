import DBZoneEval

/-! The pinning estimate does not require a second moment of the
cluster score. The fourth moment of the original signed field suffices. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Cross.Cordon.Zone
open Grid RealBox

variable {m N : ℕ} {b : Bool} {x : Cell} {d : Dir} {t : ℝ}
    {B : RealBox (Site m)} {S : Finset (Site m × Site m)}
    (Z : Zone m b N x d)

def test (B : RealBox (Site m)) (t : ℝ) (u : InPatch Z.I) :=
  B.markMean (ramp b N x d t) (join Z.I u 0)

lemma test_cont (B : RealBox (Site m)) (t : ℝ) : Continuous (Z.test B t) :=
  (B.markMean_cont ramp_test).comp (join_cont Z.I 0)

lemma test_bounds (h : B.Grounded) (t : ℝ) (u : InPatch Z.I) :
    0 ≤ Z.test B t u ∧ Z.test B t u ≤ 1 :=
  B.markMean_bound h ramp_test _

lemma extend_le (h : B.Grounded) :
    (∫ u,Z.test B t u ∂B.pinned Z.I) ≤ B.absolute.real (success m b N x d t) := by
  have := B.absolute_prob h
  have ht : SoftTest (ramp (m:=m) b N x d t) := ramp_test
  refine le_trans (B.pinned_mark_le Z.I h ht) ?_
  rw [← hit_prob success_meas]
  refine integral_mono ((integrable_const (1:ℝ)).mono' ht.meas.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact ht.abs _))
    (hit_int success_meas) ?_
  intro ω
  by_cases hu : ω ∈ success m b N x d t
  · rw [hit_mem hu]
    exact (ht.bound _).2
  · rw [hit_out hu,ramp_off hu]

lemma piece (h : B.Grounded) (he : B.bonds ⊆ Grid.bonds m) (ht : 0 < t)
    (hs : S ∈ B.bonds.powerset) (u : InPatch Z.I) :
    B.jointSlice Z.I S (ramp b N x d t) u * Z.gathered S u ≤
      B.slice Z.I 0 u * B.bondProb S (join Z.I u 0) * (2*t^2) := by
  let a := B.slice Z.I 0 u * B.bondProb S (join Z.I u 0)
  have ha : 0 ≤ a := mul_nonneg (B.weight_pos _).le (B.bondProb_pos S h _)
  rw [jointSlice,←mul_assoc]
  apply le_trans _ (le_refl (a*(2*t^2)))
  by_cases hp : B.bondProb S (join Z.I u 0) = 0
  · simp only [hp,mul_zero,zero_mul,a,le_refl]
  let ω := radialMark (join Z.I u 0,S)
  have hb := (show SoftTest (ramp (m:=m) b N x d t) from ramp_test).bound ω
  change a*(1-ramp b N x d t ω)*Z.gathered S u ≤ _
  rcases le_total (2*t^2) (score b N x d ω) with H|H
  · rw [ramp_on ht H,sub_self,mul_zero,zero_mul]
    positivity
  apply le_trans (mul_le_mul_of_nonneg_left ((Z.score_ge he (mem_powerset.mp hs) hp).trans H)
    (mul_nonneg ha (sub_nonneg.mpr hb.2)))
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha (sub_le_self _ hb.1))
    (by positivity)

theorem residual (h : B.Grounded) (he : B.bonds ⊆ Grid.bonds m) (ht : 0 < t) :
    (∫ u, Z.charge u * (1-Z.test B t u) ∂B.pinned Z.I) ≤ 2*t^2 := by
  let F := ramp (m:=m) b N x d t
  have h₀ (u : InPatch Z.I) :
      B.slice Z.I 0 u * (Z.charge u * (1-Z.test B t u)) =
        ∑ S ∈ B.bonds.powerset, B.jointSlice Z.I S F u * Z.charge u := by
    have hv : 1 - Z.test B t u =
        ∑ S ∈ B.bonds.powerset, B.bondProb S (join Z.I u 0) *
          (1-F (radialMark (join Z.I u 0,S))) := by
      simp only [test,markMean,F,mul_sub,mul_one,sum_sub_distrib,B.bondProd]
    rw [hv]
    simp only [mul_sum,jointSlice]
    exact sum_congr rfl fun S _ => by ring
  have hi S (hs : S ∈ B.bonds.powerset) := Z.slice_terms h hs (show SoftTest F from ramp_test)
  rw [B.pinned_eval,div_le_iff₀ (B.slice_pos Z.I h 0)]
  simp_rw [h₀]
  rw [integral_finsetSum _ (fun S hs => (hi S hs).1),
    sum_congr rfl (fun S hs => (hi S hs).2.2),
    ←integral_finsetSum _ (fun S hs => (hi S hs).2.1),mul_comm (2*t^2), ←integral_mul_const]
  apply integral_mono (integrable_finsetSum _ (fun S hs => (hi S hs).2.1))
    ((B.slice_int Z.I h 0).mul_const _)
  intro u
  apply le_trans (sum_le_sum fun S hs => Z.piece h he ht hs u)
  rw [←sum_mul,←mul_sum,B.bondProd,mul_one]

end Debye.Cross.Cordon.Zone
